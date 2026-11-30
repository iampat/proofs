import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import PiTower.Verified.AbstractExpImplications
import PiTower.Verified.AsymmetricGelfondAndBarrierLw
import PiTower.Verified.BarrierModelsSatisfyAil
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.CoupledComplexTowerRank4
import PiTower.Verified.Defs
import PiTower.Verified.ExponentialFieldBarrier
import PiTower.Verified.FrozenRound4
import PiTower.Verified.FrozenRound5
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.HeightUniformBarrierAndNivenExp
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.LogTranscendence
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.ObstructionTheory
import PiTower.Verified.PiTranscendental
import PiTower.Verified.RationalTowers
import PiTower.Verified.SchanuelImpliesTet4

/-!
# Round 6 Moonshot Track `R6.M3a`: Why Ordinary & Strong Four Exponentials Fail Lock 1, and Exact Minimal Zero-Defect Schanuel Ranks for `π^π`, `2^{2^{√2}}`, `^4(22/7)`, and `^4 π`

This module formalizes four tightly connected moonshot results for `T_R5_4a–d`:

1. **Waldschmidt–Roy Strong Four Exponentials Follows From `(AIL)` (`S1_StrongFourExp`):**
   We define both the full `span_{ℚ̄}({1} ∪ ℒ)` formulation (`SatisfiesStrongFourExpFull`,
   `StrongFourExponentialsFullProp`) and the algebraic-shift `exp(xᵢ yⱼ - βᵢⱼ)` formulation
   (`SatisfiesStrongFourExp`, `StrongFourExponentialsProp`). Using an elementary bivariate
   `MvPolynomial →+* Polynomial (MvPolynomial)` degree elimination (`exists_proportional_of_affine_det_zero`),
   we prove `strongFourExpFull_of_ail` and `strongFourExp_of_ail`: in every algebraically closed
   characteristic-zero exponential field `(K, E)`, `SatisfiesAIL K E` implies BOTH forms of
   Strong Four Exponentials. Over `ℂ`, combining `StrongFourExponentialsProp` with unconditional
   Gelfond–Schneider yields `FourExponentialsConjecture` (`strongFourExponentials_implies_fourExponentials`).
   We also derive the exact non-contradictory conditional consequences of `StrongFourExponentialsProp`
   under `2^{2^{√2}} ∈ ℚ` (`2^{√2} ∉ qbarSpanLogs`) and under `π^π ∈ ℚ` (`log π ∉ qbarSpanLogs`).

2. **Lock-1 Insufficiency of Ordinary AND Strong Four Exponentials + Exact `(n - 1)` Sharpness
   (`S2_Lock1Insufficiency`):**
   Combining `strongFourExpFull_of_ail` with `HeightUniformBarrierAndNivenExp` and
   `BarrierSchanuelDefectAndEulerGs`, we package countable algebraically closed characteristic-zero
   exponential fields `(K, E)` satisfying `Strong4EFull + Strong4E + 4E + 5E + 6E + LW + AIL + Defect-1`
   together with **full zero-defect `n`-tuple Schanuel over `ℚ` up to `n ≤ k`** in which:
   - `^h π_K = N` holds for every `h ≥ 2` and `N ≥ 2` (with zero-defect Schanuel up to `n ≤ h`);
   - `π_K^{π_K} = N` holds (with zero-defect Schanuel up to `n ≤ 2`);
   - `^4 π_K = N` holds with standard cyclic kernel `2 i_K π_K ℤ` (with zero-defect Schanuel up to `n ≤ 4`);
   - `^4_λ r = N` holds for every non-integer rational `r > 1` (including `r = 22/7`) with cyclic
     kernel `τ ℤ` (with zero-defect Schanuel up to `n ≤ 2`).

3. **Concrete Complex `O3` Vacuum Obstructions for Ordinary Four Exponentials (`S3_FourExpVacuum`):**
   We prove unconditionally on `ℂ` that the canonical `2 × 2` exponential grids for `π^π`
   (`(1, π) × (log π, i)`), for `2^{2^{√2}}` (`(1, √2) × (log 2, √2 log 2)` and
   `(1, 2^{√2}) × (log 2, √2 log 2)`), and for `^4 r` (`(1, ^3 r) × (log r, ^2 r · log r)`, incl. `22/7`)
   already contain an unconditionally transcendental entry (`π`, `e^i`, `2^{√2}`, or `^3 r`),
   rendering `FourExponentialsConjecture` vacuous on all of them.

4. **Exact Minimal `n`-Tuple Zero-Defect Schanuel Ranks & `O3` Sharpness (`S4`–`S6`):**
   Using prime-logarithm independence (`linearIndependent_log_primes`), we prove rank monotonicity
   `RealSchanuelProp n → RealSchanuelProp m` and `ComplexSchanuelProp n → ComplexSchanuelProp m`
   for `m ≤ n` plus `ComplexSchanuelProp n → RealSchanuelProp n`. We then establish exact minimal
   pointwise zero-defect ranks:
   - `2^{2^{√2}}`: **real `n = 3`** (`RealSchanuelAt ![log 2, √2 log 2, 2^{√2} log 2]` ⇒ `Transcendental`, `T_R5_4c`, zero `iπ`);
   - `^4 r` (`T_R5_4a`) and `^4(22/7)` (`T_R5_4b`): **real `n = 3`** (`RealSchanuelAt ![log r, (^2 r) log r, (^3 r) log r]` ⇒ `Transcendental`, zero `iπ`, sharp against `n ≤ 2` Lock-1 model);
   - `π^π`: **complex `n = 3`** (`SchanuelAt ![i π, log π, π log π]` ⇒ `Transcendental`, `T_R5_4c`, `iπ` and `n = 3` both sharp against `n ≤ 2` Lock-1 model & real 2-tuple ceiling);
   - `^4 π` (`T_R5_4d`): **complex `n = 5`** (`ComplexSchanuelProp 5` ⇒ `Transcendental`, `T_R5_4d`, `iπ` and `n = 5` both sharp against `n ≤ 4` cyclic-kernel Lock-1 model & real 4-tuple ceiling).

## O5 Novelty & Evidence Ledger (dated check 2026-11-29)
- `(AIL) ⇒ Strong Four Exponentials` (`strongFourExpFull_of_ail`, `strongFourExp_of_ail`),
  Lock-1 insufficiency of Strong Four Exponentials and exact `n ≤ k` zero-defect sharpness
  packaging, prime-log Schanuel rank monotonicity (`realSchanuel_antitone`,
  `complexSchanuel_antitone`), and `N`-free real `n = 3` / complex `n = 3, 5` minimal-rank
  characterizations: **first formalization** (conditional reductions tagged `restatement (conditional)`
  with zero unconditional breakthrough credit).
- Prior art: M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren
  326 (2000), Conjecture 1.13 & Ch. 11; D. Roy (1992); B. Zilber, *Ann. Pure Appl. Logic* 132 (2005).
- Evidence class: **Lean kernel**. External / Human Gate: **no**. No `new mathematics` claim.
-/

namespace PiTower.MoonshotFourExpAndTowerReductions

open scoped Cardinal Polynomial
open PiTower.FrozenRound4 PiTower.BarrierModelsSatisfyAil PiTower.AsymmetricGelfondAndBarrierLw
  PiTower.BarrierSchanuelDefectAndEulerGs

/-! ## Section 1: Waldschmidt–Roy Strong Four Exponentials & `(AIL) ⇒ (Strong 4E)` -/

section S1_StrongFourExp

/-- The set `ℒ = {w ∈ K | IsAlgebraic ℚ (E w)}` of logarithms of algebraic numbers in `(K, E)`. -/
def logSet (K : Type) [Field K] [CharZero K] (E : K → Kˣ) : Set K :=
  {w : K | IsAlgebraic ℚ ((E w : Kˣ) : K)}

/-- The `ℚ̄`-linear span `span_{ℚ̄}({1} ∪ ℒ)` of `1` and logarithms of algebraic numbers in `(K, E)`. -/
noncomputable def qbarSpanLogs (K : Type) [Field K] [CharZero K] (E : K → Kˣ) :
    Submodule ↥(algebraicClosure ℚ K) K :=
  Submodule.span ↥(algebraicClosure ℚ K) (insert (1 : K) (logSet K E))

/-- **Waldschmidt–Roy Full Strong Four Exponentials Property** in `(K, E)`:
for any two `ℚ̄`-linearly independent pairs `x, y : Fin 2 → K`, not all four products
`x i * y j` can lie in `span_{ℚ̄}({1} ∪ ℒ)`. -/
def SatisfiesStrongFourExpFull (K : Type) [Field K] [CharZero K] (E : K → Kˣ) : Prop :=
  ∀ (x y : Fin 2 → K),
    LinearIndependent ↥(algebraicClosure ℚ K) x →
    LinearIndependent ↥(algebraicClosure ℚ K) y →
    ∃ (i j : Fin 2), x i * y j ∉ qbarSpanLogs K E

/-- **Waldschmidt Strong Four Exponentials Property (algebraic-shift form, *DALAG* Conj. 1.13):**
for any two `ℚ̄`-linearly independent pairs `x, y : Fin 2 → K` and algebraic shifts
`β : Fin 2 → Fin 2 → K`, at least one of the four values `E (x i * y j - β i j)` is
transcendental over `ℚ`. -/
def SatisfiesStrongFourExp (K : Type) [Field K] [CharZero K] (E : K → Kˣ) : Prop :=
  ∀ (x y : Fin 2 → K) (β : Fin 2 → Fin 2 → K),
    LinearIndependent ↥(algebraicClosure ℚ K) x →
    LinearIndependent ↥(algebraicClosure ℚ K) y →
    (∀ i j, IsAlgebraic ℚ (β i j)) →
    ∃ (i j : Fin 2), Transcendental ℚ ((E (x i * y j - β i j) : Kˣ) : K)

/-- The full `span_{ℚ̄}({1} ∪ ℒ)` Strong Four Exponentials property implies the algebraic-shift
`exp(xᵢ yⱼ - βᵢⱼ)` form. -/
theorem satisfiesStrongFourExp_of_full {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    (hfull : SatisfiesStrongFourExpFull K E) : SatisfiesStrongFourExp K E := by
  intro x y β hx hy hβ
  by_contra hall
  push Not at hall
  obtain ⟨i, j, hnot⟩ := hfull x y hx hy
  apply hnot
  have h1 : (1 : K) ∈ qbarSpanLogs K E :=
    Submodule.subset_span (Set.mem_insert (1 : K) (logSet K E))
  have hlog : x i * y j - β i j ∈ qbarSpanLogs K E :=
    Submodule.subset_span (Set.mem_insert_of_mem (1 : K) (of_not_not (hall i j)))
  let βQ : ↥(algebraicClosure ℚ K) := ⟨β i j, mem_algebraicClosure_iff.mpr (hβ i j)⟩
  have hβ_mem : β i j ∈ qbarSpanLogs K E := by
    have hsmul : βQ • (1 : K) = β i j := by
      change (β i j) * (1 : K) = β i j
      ring
    rw [← hsmul]
    exact Submodule.smul_mem _ βQ h1
  have hsum : (x i * y j - β i j) + β i j = x i * y j := sub_add_cancel _ _
  rw [← hsum]
  exact Submodule.add_mem _ hlog hβ_mem

/-- Helper: affine-linear polynomial `C c + ∑ k, C (a k) * X k` over a field `F`. -/
noncomputable def affineMvPoly {F : Type*} [CommRing F] {r : ℕ}
    (c : F) (a : Fin r → F) : MvPolynomial (Fin r) F :=
  MvPolynomial.C c + ∑ k : Fin r, MvPolynomial.C (a k) * MvPolynomial.X k

/-- Homogeneous linear part `∑ k, C (a k) * X k`. -/
noncomputable def linearMvPoly {F : Type*} [CommRing F] {r : ℕ}
    (a : Fin r → F) : MvPolynomial (Fin r) F :=
  ∑ k : Fin r, MvPolynomial.C (a k) * MvPolynomial.X k

private theorem linearMvPoly_coeff_single {F : Type*} [CommRing F] {r : ℕ}
    (a : Fin r → F) (t : Fin r) :
    (linearMvPoly a).coeff (Finsupp.single t 1) = a t := by
  unfold linearMvPoly
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single t]
  · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  · intro k _ hkt
    have hne : Finsupp.single k (1 : ℕ) ≠ Finsupp.single t 1 := by
      intro heq
      have h1 := congrArg (fun f : Fin r →₀ ℕ => f k) heq
      simp [hkt] at h1
    simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]
  · intro ht; exact absurd (Finset.mem_univ t) ht

private theorem linearMvPoly_support_sum_eq_one {F : Type*} [CommRing F] {r : ℕ}
    (a : Fin r → F) (d : Fin r →₀ ℕ) (hd : (linearMvPoly a).coeff d ≠ 0) :
    d.sum (fun _ e => e) = 1 := by
  by_contra hne
  apply hd
  unfold linearMvPoly
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hsingle : Finsupp.single k (1 : ℕ) ≠ d := by
    intro heq
    apply hne
    rw [← heq]
    simp
  simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hsingle]

private theorem linearMvPoly_totalDegree_le_one {F : Type*} [CommRing F] {r : ℕ}
    (a : Fin r → F) : (linearMvPoly a).totalDegree ≤ 1 := by
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun d hd => ?_
  rw [linearMvPoly_support_sum_eq_one a d (MvPolynomial.mem_support_iff.mp hd)]

private theorem affineMvPoly_totalDegree_le_one {F : Type*} [CommRing F] {r : ℕ}
    (c : F) (a : Fin r → F) : (affineMvPoly c a).totalDegree ≤ 1 := by
  change (MvPolynomial.C c + linearMvPoly a).totalDegree ≤ 1
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (linearMvPoly_totalDegree_le_one a))
  rw [MvPolynomial.totalDegree_C]
  exact Nat.zero_le 1

private theorem linearMvPoly_mul_coeff_eq_zero_of_ne_two {F : Type*} [CommRing F] {r : ℕ}
    (a b : Fin r → F) (d : Fin r →₀ ℕ) (hd : d.sum (fun _ e => e) ≠ 2) :
    (linearMvPoly a * linearMvPoly b).coeff d = 0 := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  by_cases ha : (linearMvPoly a).coeff x.1 = 0
  · simp [ha]
  · by_cases hb : (linearMvPoly b).coeff x.2 = 0
    · simp [hb]
    · exfalso
      apply hd
      have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
      rw [← hsum, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        linearMvPoly_support_sum_eq_one a x.1 ha,
        linearMvPoly_support_sum_eq_one b x.2 hb]

/-- **Core Rank-1 Affine-Linear Factorization Lemma:**
Over any field `F`, if four affine-linear multivariate polynomials `P i j = c i j + ∑ k, a i j k * X k`
satisfy `P 0 0 ≠ 0` and `P 0 0 * P 1 1 = P 0 1 * P 1 0`, then either `P 0 1` or `P 1 0` is a
scalar multiple of `P 0 0` over `F`. -/
theorem exists_proportional_of_affine_det_zero {F : Type*} [Field F] {r : ℕ}
    (c : Fin 2 → Fin 2 → F) (a : Fin 2 → Fin 2 → Fin r → F)
    (hP00 : affineMvPoly (c 0 0) (a 0 0) ≠ 0)
    (hdet : affineMvPoly (c 0 0) (a 0 0) * affineMvPoly (c 1 1) (a 1 1) =
      affineMvPoly (c 0 1) (a 0 1) * affineMvPoly (c 1 0) (a 1 0)) :
    (∃ q : F, affineMvPoly (c 0 1) (a 0 1) = MvPolynomial.C q * affineMvPoly (c 0 0) (a 0 0)) ∨
      (∃ q : F, affineMvPoly (c 1 0) (a 1 0) = MvPolynomial.C q * affineMvPoly (c 0 0) (a 0 0)) := by
  classical
  set P00 := affineMvPoly (c 0 0) (a 0 0) with hP00_def
  set P01 := affineMvPoly (c 0 1) (a 0 1) with hP01_def
  set P10 := affineMvPoly (c 1 0) (a 1 0) with hP10_def
  set P11 := affineMvPoly (c 1 1) (a 1 1) with hP11_def
  by_cases hlin0 : ∀ t : Fin r, a 0 0 t = 0
  · -- Case A: `P00 = C (c 0 0)` is a nonzero constant; degree-2 homogeneous part forces `L01 * L10 = 0`.
    have hP00_eq : P00 = MvPolynomial.C (c 0 0) := by
      simp [hP00_def, affineMvPoly, hlin0]
    have hc00 : c 0 0 ≠ 0 := by
      intro h0
      apply hP00
      rw [hP00_eq, h0, map_zero]
    set L01 := linearMvPoly (a 0 1) with hL01_def
    set L10 := linearMvPoly (a 1 0) with hL10_def
    have hLprod : L01 * L10 = 0 := by
      ext d
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hd2 : d.sum (fun _ e => e) = 2
      · -- The degree-2 part of `P01 * P10` equals `L01 * L10`, while `C (c 0 0) * P11` has degree ≤ 1.
        have hP01_split : P01 = MvPolynomial.C (c 0 1) + L01 := rfl
        have hP10_split : P10 = MvPolynomial.C (c 1 0) + L10 := rfl
        have hdeg_le1 : ∀ p : MvPolynomial (Fin r) F, p.totalDegree ≤ 1 → p.coeff d = 0 := by
          intro p hp
          by_contra hne
          have hmem : d ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
          have hle : d.sum (fun _ e => e) ≤ p.totalDegree :=
            Finset.le_sup (f := fun s : Fin r →₀ ℕ => s.sum fun _ e => e) hmem
          omega
        have hlhs0 : (P00 * P11).coeff d = 0 := by
          apply hdeg_le1
          rw [hP00_eq]
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          simpa using affineMvPoly_totalDegree_le_one (c 1 1) (a 1 1)
        have hdegC : (MvPolynomial.C (c 0 1) * MvPolynomial.C (c 1 0) :
            MvPolynomial (Fin r) F).coeff d = 0 := by
          apply hdeg_le1
          rw [← map_mul, MvPolynomial.totalDegree_C]
          exact Nat.zero_le 1
        have hdeg1 : (MvPolynomial.C (c 0 1) * L10).coeff d = 0 := by
          apply hdeg_le1
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          simpa using linearMvPoly_totalDegree_le_one (a 1 0)
        have hdeg2 : (L01 * MvPolynomial.C (c 1 0)).coeff d = 0 := by
          apply hdeg_le1
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          simpa using linearMvPoly_totalDegree_le_one (a 0 1)
        have hrhs : P01 * P10 = MvPolynomial.C (c 0 1) * MvPolynomial.C (c 1 0) +
            MvPolynomial.C (c 0 1) * L10 + L01 * MvPolynomial.C (c 1 0) + L01 * L10 := by
          rw [hP01_split, hP10_split]; ring
        have hcoeff := congrArg (fun p : MvPolynomial (Fin r) F => p.coeff d) hdet
        rw [hlhs0, hrhs] at hcoeff
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hdegC, hdeg1, hdeg2,
          zero_add] at hcoeff
        exact hcoeff.symm
      · exact linearMvPoly_mul_coeff_eq_zero_of_ne_two (a 0 1) (a 1 0) d hd2
    rcases mul_eq_zero.mp hLprod with hL01 | hL10
    · left
      refine ⟨c 0 1 / c 0 0, ?_⟩
      have hP01_eq : P01 = MvPolynomial.C (c 0 1) := by
        change MvPolynomial.C (c 0 1) + L01 = _
        rw [hL01, add_zero]
      rw [hP01_eq, hP00_eq, ← map_mul, div_mul_cancel₀ _ hc00]
    · right
      refine ⟨c 1 0 / c 0 0, ?_⟩
      have hP10_eq : P10 = MvPolynomial.C (c 1 0) := by
        change MvPolynomial.C (c 1 0) + L10 = _
        rw [hL10, add_zero]
      rw [hP10_eq, hP00_eq, ← map_mul, div_mul_cancel₀ _ hc00]
  · -- Case B: some `a 0 0 t ≠ 0`. Eliminate `X t` from `P01` and `P10` via `φ : MvPoly →+* Poly MvPoly`.
    push Not at hlin0
    obtain ⟨t, ht⟩ := hlin0
    let q01 : F := a 0 1 t / a 0 0 t
    let q10 : F := a 1 0 t / a 0 0 t
    let r01 : MvPolynomial (Fin r) F := P01 - MvPolynomial.C q01 * P00
    let r10 : MvPolynomial (Fin r) F := P10 - MvPolynomial.C q10 * P00
    let Q : MvPolynomial (Fin r) F :=
      P11 - MvPolynomial.C (q01 * q10) * P00 - MvPolynomial.C q01 * r10 - MvPolynomial.C q10 * r01
    have hfactor : P00 * Q = r01 * r10 := by
      have h01 : P01 = MvPolynomial.C q01 * P00 + r01 := by simp [r01]
      have h10 : P10 = MvPolynomial.C q10 * P00 + r10 := by simp [r10]
      dsimp only [Q]
      rw [map_mul]
      linear_combination hdet + (MvPolynomial.C q01 * P00) * (h10.symm) +
        r10 * (h01.symm) - P01 * h10 + P01 * h10
    -- Ring hom viewing `X t` as the univariate indeterminate `Polynomial.X` over `MvPolynomial (Fin r) F`.
    let φ : MvPolynomial (Fin r) F →+* Polynomial (MvPolynomial (Fin r) F) :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
        (fun k => if k = t then Polynomial.X else Polynomial.C (MvPolynomial.X k))
    have hφ_C : ∀ x : F, φ (MvPolynomial.C x) = Polynomial.C (MvPolynomial.C x) := fun x => by
      simp [φ]
    have hφ_X : ∀ k : Fin r,
        φ (MvPolynomial.X k) = if k = t then Polynomial.X else Polynomial.C (MvPolynomial.X k) :=
      fun k => by simp [φ]
    have hφ_affine : ∀ (c0 : F) (a0 : Fin r → F),
        φ (affineMvPoly c0 a0) =
          Polynomial.C (MvPolynomial.C c0 +
            ∑ k ∈ Finset.univ.erase t, MvPolynomial.C (a0 k) * MvPolynomial.X k) +
          Polynomial.C (MvPolynomial.C (a0 t)) * Polynomial.X := by
      intro c0 a0
      unfold affineMvPoly
      rw [map_add, map_sum, hφ_C, ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
      simp only [map_mul, hφ_C, hφ_X, ↓reduceIte]
      have hsum_er :
          ∑ k ∈ Finset.univ.erase t,
              Polynomial.C (MvPolynomial.C (a0 k)) *
                (if k = t then Polynomial.X else Polynomial.C (MvPolynomial.X k)) =
            Polynomial.C (∑ k ∈ Finset.univ.erase t, MvPolynomial.C (a0 k) * MvPolynomial.X k) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkt : k ≠ t := (Finset.mem_erase.mp hk).1
        rw [ite_eq_right hkt, ← map_mul]
      rw [hsum_er, map_add]
      ring
    -- `φ P00` has `natDegree = 1` because its `X`-coefficient is `C (a 0 0 t) ≠ 0`.
    let b00 : MvPolynomial (Fin r) F :=
      MvPolynomial.C (c 0 0) +
        ∑ k ∈ Finset.univ.erase t, MvPolynomial.C (a 0 0 k) * MvPolynomial.X k
    have hφ_P00 : φ P00 = Polynomial.C (MvPolynomial.C (a 0 0 t)) * Polynomial.X + Polynomial.C b00 := by
      rw [hP00_def, hφ_affine, add_comm]
    have hC_ne : (MvPolynomial.C (a 0 0 t) : MvPolynomial (Fin r) F) ≠ 0 := by
      intro h0
      exact ht (MvPolynomial.C_injective (Fin r) F (by simpa using h0))
    have hdeg_P00 : (φ P00).natDegree = 1 := by
      rw [hφ_P00]
      have h1 : (Polynomial.C (MvPolynomial.C (a 0 0 t)) * Polynomial.X).natDegree = 1 :=
        Polynomial.natDegree_C_mul_X _ hC_ne
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C, h1]; exact zero_lt_one), h1]
    -- Both `φ r01` and `φ r10` are constant polynomials in `Polynomial (MvPolynomial (Fin r) F)`.
    have hφ_r01 : ∃ s01 : MvPolynomial (Fin r) F, φ r01 = Polynomial.C s01 := by
      refine ⟨(MvPolynomial.C (c 0 1) +
        ∑ k ∈ Finset.univ.erase t, MvPolynomial.C (a 0 1 k) * MvPolynomial.X k) -
        MvPolynomial.C q01 * b00, ?_⟩
      dsimp only [r01]
      rw [map_sub, map_mul, hφ_C, hP01_def, hφ_affine, hφ_P00, map_sub, map_mul]
      have hq : MvPolynomial.C q01 * MvPolynomial.C (a 0 0 t) =
          (MvPolynomial.C (a 0 1 t) : MvPolynomial (Fin r) F) := by
        rw [← map_mul]; simp [q01, ht]
      have hqC : Polynomial.C (MvPolynomial.C q01) * Polynomial.C (MvPolynomial.C (a 0 0 t)) =
          Polynomial.C (MvPolynomial.C (a 0 1 t) : MvPolynomial (Fin r) F) := by
        rw [← map_mul, hq]
      linear_combination -hqC * Polynomial.X
    have hφ_r10 : ∃ s10 : MvPolynomial (Fin r) F, φ r10 = Polynomial.C s10 := by
      refine ⟨(MvPolynomial.C (c 1 0) +
        ∑ k ∈ Finset.univ.erase t, MvPolynomial.C (a 1 0 k) * MvPolynomial.X k) -
        MvPolynomial.C q10 * b00, ?_⟩
      dsimp only [r10]
      rw [map_sub, map_mul, hφ_C, hP10_def, hφ_affine, hφ_P00, map_sub, map_mul]
      have hq : MvPolynomial.C q10 * MvPolynomial.C (a 0 0 t) =
          (MvPolynomial.C (a 1 0 t) : MvPolynomial (Fin r) F) := by
        rw [← map_mul]; simp [q10, ht]
      have hqC : Polynomial.C (MvPolynomial.C q10) * Polynomial.C (MvPolynomial.C (a 0 0 t)) =
          Polynomial.C (MvPolynomial.C (a 1 0 t) : MvPolynomial (Fin r) F) := by
        rw [← map_mul, hq]
      linear_combination -hqC * Polynomial.X
    obtain ⟨s01, hs01⟩ := hφ_r01
    obtain ⟨s10, hs10⟩ := hφ_r10
    have hφ_eq : φ P00 * φ Q = Polynomial.C (s01 * s10) := by
      have h := congrArg φ hfactor
      rw [map_mul, map_mul, hs01, hs10, ← Polynomial.C_mul] at h
      exact h
    have hφP00_ne : φ P00 ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg_P00
      norm_num at hdeg_P00
    have hφQ_zero : φ Q = 0 := by
      by_contra hQne
      have hdeg_mul := Polynomial.natDegree_mul hφP00_ne hQne
      rw [hφ_eq, Polynomial.natDegree_C, hdeg_P00] at hdeg_mul
      omega
    have hprod_C : Polynomial.C (s01 * s10) = 0 := by
      rw [← hφ_eq, hφQ_zero, mul_zero]
    have hs_prod : s01 * s10 = 0 := Polynomial.C_injective (by simpa using hprod_C)
    -- Also `φ` restricted to polynomials not containing `X t` is `Polynomial.C`, so `r01 = s01` and `r10 = s10`.
    have hr01_eq : r01 = s01 := by
      have h0 : φ r01 = Polynomial.C s01 := hs01
      -- Evaluate `Polynomial.X ↦ X t` to invert `φ`!
      let ψ : Polynomial (MvPolynomial (Fin r) F) →+* MvPolynomial (Fin r) F :=
        Polynomial.eval₂RingHom (RingHom.id _) (MvPolynomial.X t)
      have hψφ : ∀ p : MvPolynomial (Fin r) F, ψ (φ p) = p := by
        intro p
        have hcomp : ψ.comp φ = RingHom.id _ := by
          apply MvPolynomial.ringHom_ext
          · intro x; simp [ψ, φ]
          · intro k; by_cases hkt : k = t <;> simp [ψ, φ, hkt]
        exact congrArg (fun f => f p) hcomp
      have h1 := congrArg ψ h0
      rw [hψφ] at h1
      simpa [ψ] using h1
    have hr10_eq : r10 = s10 := by
      let ψ : Polynomial (MvPolynomial (Fin r) F) →+* MvPolynomial (Fin r) F :=
        Polynomial.eval₂RingHom (RingHom.id _) (MvPolynomial.X t)
      have hψφ : ∀ p : MvPolynomial (Fin r) F, ψ (φ p) = p := by
        intro p
        have hcomp : ψ.comp φ = RingHom.id _ := by
          apply MvPolynomial.ringHom_ext
          · intro x; simp [ψ, φ]
          · intro k; by_cases hkt : k = t <;> simp [ψ, φ, hkt]
        exact congrArg (fun f => f p) hcomp
      have h1 := congrArg ψ hs10
      rw [hψφ] at h1
      simpa [ψ] using h1
    rcases mul_eq_zero.mp hs_prod with hs01_0 | hs10_0
    · left
      refine ⟨q01, ?_⟩
      have hr0 : r01 = 0 := hr01_eq.trans hs01_0
      exact sub_eq_zero.mp hr0
    · right
      refine ⟨q10, ?_⟩
      have hr0 : r10 = 0 := hr10_eq.trans hs10_0
      exact sub_eq_zero.mp hr0

/-- **Master Theorem (`(AIL) ⇒ Full Strong Four Exponentials`):**
In every algebraically closed characteristic-zero exponential field `(K, E)` with homomorphism `E`,
Algebraic Independence of Logarithms `(AIL)` unconditionally implies Waldschmidt–Roy's full
Strong Four Exponentials Property (`SatisfiesStrongFourExpFull K E`). -/
theorem strongFourExpFull_of_ail {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {E : K → Kˣ} (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b)
    (hAIL : SatisfiesAIL K E) :
    SatisfiesStrongFourExpFull K E := by
  classical
  intro x y hx hy
  by_contra hnot
  push Not at hnot
  let Qb := algebraicClosure ℚ K
  -- Extract a finite subset of `logSet K E` spanning all four products `x i * y j` over `ℚ̄` with `1`.
  have hfin : ∀ i j : Fin 2, ∃ s : Finset K,
      (∀ w ∈ s, w ∈ logSet K E) ∧
        x i * y j ∈ Submodule.span ↥Qb (insert (1 : K) (s : Set K)) := by
    intro i j
    obtain ⟨t, ht_sub, hmem⟩ := Submodule.mem_span_finite_of_mem_span (hnot i j)
    let s : Finset K := t.filter (fun w => w ∈ logSet K E)
    refine ⟨s, fun w hw => (Finset.mem_filter.mp hw).2, ?_⟩
    refine Submodule.span_mono ?_ hmem
    intro w hw
    have hwt := ht_sub hw
    rcases Set.mem_insert_iff.mp hwt with rfl | hwlog
    · exact Set.mem_insert 1 _
    · exact Set.mem_insert_of_mem 1 (Finset.mem_filter.mpr ⟨hw, hwlog⟩)
  choose sf hsf_log hsf_mem using hfin
  let S : Finset K :=
    (sf 0 0) ∪ (sf 0 1) ∪ (sf 1 0) ∪ (sf 1 1)
  have hS_log : ∀ w ∈ (S : Set K), IsAlgebraic ℚ ((E w : Kˣ) : K) := by
    intro w hw
    simp only [S, Finset.coe_union, Set.mem_union] at hw
    rcases hw with ((h | h) | h) | h
    · exact hsf_log 0 0 w h
    · exact hsf_log 0 1 w h
    · exact hsf_log 1 0 w h
    · exact hsf_log 1 1 w h
  -- Take a `ℚ`-basis `u : Fin r → K` of `W = span_ℚ S`.
  let W : Submodule ℚ K := Submodule.span ℚ (S : Set K)
  have : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ S.finite_toSet
  let b := Module.finBasis ℚ W
  let r : ℕ := Module.finrank ℚ W
  let u : Fin r → K := fun k => (b k : K)
  have hu_li : LinearIndependent ℚ u := b.linearIndependent.map' W.subtype W.ker_subtype
  have hu_algE : ∀ k : Fin r, IsAlgebraic ℚ ((E (u k) : Kˣ) : K) := fun k =>
    isAlgebraic_E_of_mem_span h0 hadd hS_log (b k).2
  have hu_ind_Q : AlgebraicIndependent ℚ u := hAIL u hu_li hu_algE
  have hu_ind_Qb : AlgebraicIndependent ↥Qb u := hu_ind_Q.extendScalars ↥Qb
  -- Every `w ∈ S` lies in `Submodule.span ↥Qb (Set.range u)`.
  have hS_span_Qb : (S : Set K) ⊆ (Submodule.span ↥Qb (Set.range u) : Set K) := by
    intro w hwS
    have hwW : w ∈ W := Submodule.subset_span hwS
    have hrepr : (⟨w, hwW⟩ : W) = ∑ k : Fin r, b.repr ⟨w, hwW⟩ k • b k := (b.sum_repr _).symm
    have hw_eq : w = ∑ k : Fin r, (algebraMap ℚ ↥Qb (b.repr ⟨w, hwW⟩ k)) • u k := by
      have h1 := congrArg (fun z : W => (z : K)) hrepr
      rw [Submodule.coe_sum] at h1
      refine h1.trans (Finset.sum_congr rfl fun k _ => ?_)
      change (b.repr ⟨w, hwW⟩ k : ℚ) • (b k : K) = _
      rw [Rat.smul_def, Algebra.smul_def]
      rfl
    rw [hw_eq]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  -- Express each `x i * y j` as `c i j • 1 + ∑ k, a i j k • u k` with `c, a ∈ ℚ̄`.
  have hrepr_prod : ∀ i j : Fin 2, ∃ (c0 : ↥Qb) (a0 : Fin r → ↥Qb),
      x i * y j = (c0 : K) + ∑ k : Fin r, (a0 k : K) * u k := by
    intro i j
    have hsf_le : (sf i j : Set K) ⊆ (S : Set K) := by
      intro w hw
      fin_cases i <;> fin_cases j <;> simp only [S, Finset.coe_union, Set.mem_union]
      · exact Or.inl (Or.inl (Or.inl hw))
      · exact Or.inl (Or.inl (Or.inr hw))
      · exact Or.inl (Or.inr hw)
      · exact Or.inr hw
    have hmem_u : x i * y j ∈ Submodule.span ↥Qb (insert (1 : K) (Set.range u)) := by
      have hstep1 : x i * y j ∈ Submodule.span ↥Qb (insert (1 : K) (S : Set K)) :=
        Submodule.span_mono (Set.insert_subset_insert hsf_le) (hsf_mem i j)
      have hstep2 : Submodule.span ↥Qb (insert (1 : K) (S : Set K)) ≤
          Submodule.span ↥Qb (insert (1 : K) (Set.range u)) := by
        rw [Submodule.span_le]
        rintro w (rfl | hwS)
        · exact Submodule.subset_span (Set.mem_insert 1 _)
        · exact Submodule.span_mono (Set.subset_insert 1 _) (hS_span_Qb hwS)
      exact hstep2 hstep1
    rw [Submodule.mem_span_insert] at hmem_u
    rcases hmem_u with ⟨c0, v, hv_span, hxy_eq⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hv_span
    rcases hv_span with ⟨a0, rfl⟩
    refine ⟨c0, a0, ?_⟩
    rw [hxy_eq]
    simp only [Algebra.smul_def, mul_one]
    rfl
  choose c a hca using hrepr_prod
  let P : Fin 2 → Fin 2 → MvPolynomial (Fin r) ↥Qb := fun i j => affineMvPoly (c i j) (a i j)
  have haeval_P : ∀ i j : Fin 2, MvPolynomial.aeval u (P i j) = x i * y j := by
    intro i j
    rw [hca i j]
    simp only [P, affineMvPoly, map_add, map_sum, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X]
    rfl
  have hdet_eval : MvPolynomial.aeval u (P 0 0 * P 1 1 - P 0 1 * P 1 0) = 0 := by
    simp only [map_sub, map_mul, haeval_P]
    ring
  have hdet_zero : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 0 :=
    (algebraicIndependent_iff.mp hu_ind_Qb) _ hdet_eval
  have hdet_eq : P 0 0 * P 1 1 = P 0 1 * P 1 0 := sub_eq_zero.mp hdet_zero
  have hx0 : x 0 ≠ 0 := hx.ne_zero 0
  have hy0 : y 0 ≠ 0 := hy.ne_zero 0
  have hP00_ne : P 0 0 ≠ 0 := by
    intro h0
    have := haeval_P 0 0
    rw [h0, map_zero] at this
    exact mul_ne_zero hx0 hy0 this.symm
  rcases exists_proportional_of_affine_det_zero c a hP00_ne hdet_eq with ⟨q, hq⟩ | ⟨q, hq⟩
  · -- `P 0 1 = C q * P 0 0` ⇒ `y 1 = q • y 0`, contradicting `hy`.
    have hval := congrArg (MvPolynomial.aeval u) hq
    rw [haeval_P 0 1, map_mul, MvPolynomial.aeval_C, haeval_P 0 0] at hval
    have hval' : x 0 * y 1 = (q : K) * (x 0 * y 0) := hval
    have hy_rel : y 1 = (q : K) * y 0 :=
      mul_left_cancel₀ hx0 (by linear_combination hval')
    have hdep := (Fintype.linearIndependent_iff.mp hy) ![q, -1] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
        map_neg, map_one, neg_mul, one_mul]
      change (q : K) * y 0 + -y 1 = 0
      linear_combination -hy_rel) 1
    simp at hdep
  · -- `P 1 0 = C q * P 0 0` ⇒ `x 1 = q • x 0`, contradicting `hx`.
    have hval := congrArg (MvPolynomial.aeval u) hq
    rw [haeval_P 1 0, map_mul, MvPolynomial.aeval_C, haeval_P 0 0] at hval
    have hval' : x 1 * y 0 = (q : K) * (x 0 * y 0) := hval
    have hx_rel : x 1 = (q : K) * x 0 :=
      mul_right_cancel₀ hy0 (by linear_combination hval')
    have hdep := (Fintype.linearIndependent_iff.mp hx) ![q, -1] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
        map_neg, map_one, neg_mul, one_mul]
      change (q : K) * x 0 + -x 1 = 0
      linear_combination -hx_rel) 1
    simp at hdep

/-- **Corollary (`(AIL) ⇒ Waldschmidt Strong Four Exponentials`):**
Every algebraically closed characteristic-zero exponential field satisfying `(AIL)` also satisfies
the algebraic-shift Strong Four Exponentials Property `SatisfiesStrongFourExp K E`. -/
theorem strongFourExp_of_ail {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {E : K → Kˣ} (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b)
    (hAIL : SatisfiesAIL K E) :
    SatisfiesStrongFourExp K E :=
  satisfiesStrongFourExp_of_full (strongFourExpFull_of_ail h0 hadd hAIL)

/-- Waldschmidt–Roy's Full Strong Four Exponentials Conjecture on `(ℂ, exp)`. -/
def StrongFourExponentialsFullProp : Prop :=
  SatisfiesStrongFourExpFull ℂ complexExpUnit

/-- Waldschmidt's Strong Four Exponentials Conjecture (*DALAG* Conj. 1.13) on `(ℂ, exp)`. -/
def StrongFourExponentialsProp : Prop :=
  SatisfiesStrongFourExp ℂ complexExpUnit

/-- Over `ℂ`, the full `span_{ℚ̄}({1} ∪ ℒ)` Strong Four Exponentials Conjecture implies the
algebraic-shift `exp(xᵢ yⱼ - βᵢⱼ)` Strong Four Exponentials Conjecture. -/
theorem strongFourExponentials_of_full (h : StrongFourExponentialsFullProp) :
    StrongFourExponentialsProp :=
  satisfiesStrongFourExp_of_full h

/-- Helper: a `ℚ`-linearly independent complex pair that is `ℚ̄`-linearly dependent has an
algebraic irrational ratio `v 1 / v 0`. -/
private theorem exists_alg_irrational_ratio_of_not_qbar_linIndep {v : Fin 2 → ℂ}
    (hvQ : LinearIndependent ℚ v)
    (hvQb : ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) v) :
    ∃ β : ℂ, IsAlgebraic ℚ β ∧ (¬ ∃ q : ℚ, β = (q : ℂ)) ∧ v 1 = β * v 0 := by
  have hv0 : v 0 ≠ 0 := hvQ.ne_zero 0
  rw [Fintype.not_linearIndependent_iff] at hvQb
  obtain ⟨g, hg, idx, hidx⟩ := hvQb
  have hsum : (g 0 : ℂ) * v 0 + (g 1 : ℂ) * v 1 = 0 := by
    simpa [Fin.sum_univ_two, Algebra.smul_def] using hg
  have hg1_ne : g 1 ≠ 0 := by
    intro hg1
    have hg0 : g 0 = 0 := by
      rw [hg1, ZeroMemClass.coe_zero, zero_mul, add_zero] at hsum
      have h0 : (g 0 : ℂ) = 0 := (mul_eq_zero.mp hsum).resolve_right hv0
      exact Subtype.ext h0
    fin_cases idx
    · exact hidx hg0
    · exact hidx hg1
  have hg1C : (g 1 : ℂ) ≠ 0 := fun h => hg1_ne (Subtype.ext h)
  let β : ℂ := -((g 0 : ℂ) / (g 1 : ℂ))
  have hβ_alg : IsAlgebraic ℚ β := by
    have h0 : IsAlgebraic ℚ (g 0 : ℂ) := mem_algebraicClosure_iff.mp (g 0).2
    have h1 : IsAlgebraic ℚ (g 1 : ℂ) := mem_algebraicClosure_iff.mp (g 1).2
    exact (h0.mul h1.inv).neg
  have hv1 : v 1 = β * v 0 := by
    dsimp only [β]
    field_simp [hg1C]
    linear_combination hsum
  have hβ_irr : ¬ ∃ q : ℚ, β = (q : ℂ) := by
    rintro ⟨q, hq⟩
    have hdep := (Fintype.linearIndependent_iff.mp hvQ) ![q, -1] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def,
        Rat.cast_neg, Rat.cast_one, neg_mul, one_mul]
      rw [hv1, hq]
      ring) 1
    norm_num at hdep
  exact ⟨β, hβ_alg, hβ_irr, hv1⟩

/-- **Strong Four Exponentials Implies Ordinary Four Exponentials on `ℂ`:**
If `x, y : Fin 2 → ℂ` are `ℚ`-linearly independent, either both are `ℚ̄`-linearly independent
(discharged by `StrongFourExponentialsProp` with `β = 0`), or one pair has an algebraic irrational
ratio (discharged unconditionally by Gelfond–Schneider `gelfond_schneider_complex`). -/
theorem strongFourExponentials_implies_fourExponentials
    (hS4 : StrongFourExponentialsProp) : PiTower.FourExponentialsConjecture := by
  intro x y hx hy
  have hx0 : x 0 ≠ 0 := hx.ne_zero 0
  have hy0 : y 0 ≠ 0 := hy.ne_zero 0
  by_cases hxQb : LinearIndependent ↥(algebraicClosure ℚ ℂ) x
  · by_cases hyQb : LinearIndependent ↥(algebraicClosure ℚ ℂ) y
    · obtain ⟨i, j, htr⟩ := hS4 x y (fun _ _ => 0) hxQb hyQb (fun _ _ => isAlgebraic_zero)
      refine ⟨i, j, ?_⟩
      simpa [complexExpUnit] using htr
    · obtain ⟨β, hβ_alg, hβ_irr, hy1⟩ := exists_alg_irrational_ratio_of_not_qbar_linIndep hy hyQb
      by_cases h00 : Transcendental ℚ (Complex.exp (x 0 * y 0))
      · exact ⟨0, 0, h00⟩
      · refine ⟨0, 1, ?_⟩
        have h00_alg : IsAlgebraic ℚ (Complex.exp (x 0 * y 0)) := of_not_not h00
        have harg : x 0 * y 1 = β * (x 0 * y 0) := by rw [hy1]; ring
        rw [harg]
        exact PiTower.gelfond_schneider_complex h00_alg hβ_alg hβ_irr (mul_ne_zero hx0 hy0) rfl
  · obtain ⟨β, hβ_alg, hβ_irr, hx1⟩ := exists_alg_irrational_ratio_of_not_qbar_linIndep hx hxQb
    by_cases h00 : Transcendental ℚ (Complex.exp (x 0 * y 0))
    · exact ⟨0, 0, h00⟩
    · refine ⟨1, 0, ?_⟩
      have h00_alg : IsAlgebraic ℚ (Complex.exp (x 0 * y 0)) := of_not_not h00
      have harg : x 1 * y 0 = β * (x 0 * y 0) := by rw [hx1]; ring
      rw [harg]
      exact PiTower.gelfond_schneider_complex h00_alg hβ_alg hβ_irr (mul_ne_zero hx0 hy0) rfl

end S1_StrongFourExp

/-! ## Section 2: Lock-1 Insufficiency of Ordinary & Strong Four/Five/Six Exponentials + Exact `(n - 1)` Sharpness -/

section S2_Lock1Insufficiency

/-- **Bridge Lemma:** `SatisfiesSchanuelPredimUpTo K E k` (`δ_{ℚ̄}(V) ≥ 0` on every subspace of
`finrank ≤ k`) yields the explicit tuple-form zero-defect Schanuel inequality over `ℚ` for every
tuple of length `n ≤ k`. -/
theorem schanuelTuple_of_predimUpTo {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b) {k : ℕ}
    (hup : SatisfiesSchanuelPredimUpTo K E k) :
    ∀ (n : ℕ), n ≤ k → ∀ (lam : Fin n → K), LinearIndependent ℚ lam →
      (n : Cardinal) ≤
        Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K)))) := by
  intro n hnk lam hli
  set V : Submodule ℚ K := Submodule.span ℚ (Set.range lam) with hV
  have hfin : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range lam)
  have hrank : Module.finrank ℚ V = n := by
    rw [hV, finrank_span_eq_card hli, Fintype.card_fin]
  have hP := hup V hfin (hrank.le.trans hnk)
  unfold ZilberPredimNonnegOverQBar at hP
  rw [← Module.finrank_eq_rank ℚ V, hrank, hV,
    trdeg_expGraphSet_span_eq E h0 hadd lam,
    PiTower.ExponentialFieldBarrier.trdeg_adjoin_algCl_eq] at hP
  exact hP

/-- **Lock-1 Height-Uniform Insufficiency of Strong Four Exponentials & `(h)`-Variable Schanuel (`O2`):**
For every integer height `h ≥ 2` and every `N ≥ 2`, there exists a countable algebraically closed
characteristic-zero exponential field `(K, E)` with `^h π_K = N` satisfying:
- Waldschmidt–Roy's **Full Strong Four Exponentials** (`SatisfiesStrongFourExpFull K E`) and
  algebraic-shift **Strong Four Exponentials** (`SatisfiesStrongFourExp K E`);
- `4E`, `5E`, `6E`, `Baker`, `GS`, `HL`, `AIL`, `LWOverQBar`, `LW`;
- Defect-1 Schanuel at every tuple size (`SatisfiesSchanuelDefect K E 1`);
- **Zero-defect `n`-tuple Schanuel over `ℚ` for ALL `n ≤ h`**! -/
theorem lock1_strongFourExp_insufficient_for_height_uniform_pi_tower :
    ∀ (h : ℕ) (hh : 2 ≤ h) (N : ℤ), 2 ≤ N →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ : K) (w : Fin h → K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ ((E (i_K * π_K) : Kˣ) : K) = -1 ∧ Transcendental ℚ π_K ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ w ⟨0, by omega⟩ = π_K ∧
      (∀ (j : ℕ) (hj : j + 1 < h), ((E (w ⟨j, by omega⟩ * ℓ) : Kˣ) : K) = w ⟨j + 1, hj⟩) ∧
      w ⟨h - 1, by omega⟩ = (N : K) ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesStrongFourExp K E ∧
      SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
      SatisfiesLWOverQBar K E ∧ SatisfiesLW K E ∧ SatisfiesAIL K E ∧
      SatisfiesSchanuelDefect K E 1 ∧ ¬ SatisfiesSchanuelDefect K E 0 ∧
      (∀ (n : ℕ), n ≤ h → ∀ (lam : Fin n → K), LinearIndependent ℚ lam →
        (n : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K))))) := by
  intro h hh N hN
  obtain ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w, -, -, h0, hadd, hsurj, hi, hEiπ, hπ, hEℓ, hw0,
    hwstep, hwtop, -, -, -, -, -, -, hT1, -, hT0, -, hUpTo, -, hLWQ, hLW, hAIL, -, -, -,
    h4, h5, h6⟩ :=
    PiTower.HeightUniformBarrierAndNivenExp.height_uniform_barrier_schanuel_defect_one h hh N hN
  have hS4F : SatisfiesStrongFourExpFull K E := strongFourExpFull_of_ail h0 hadd hAIL
  exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w, h0, hadd, hsurj, hi, hEiπ, hπ, hEℓ, hw0, hwstep,
    hwtop, hS4F, satisfiesStrongFourExp_of_full hS4F, h4, h5, h6, hLWQ, hLW, hAIL, hT1, hT0,
    schanuelTuple_of_predimUpTo h0 hadd hUpTo⟩

/-- **Lock-1 Insufficiency for `π^π ∉ ℚ` (`h = 2`) & Sharpness of `n = 3`:**
For every `N ≥ 2`, there exists a countable algebraically closed exponential field `(K, E)` with
`π_K^{π_K} = N` satisfying `Strong4EFull + Strong4E + 4E + 5E + 6E + LW + AIL + Defect-1` AND
**zero-defect Schanuel for every tuple of size `n ≤ 2`** (so neither Strong Four Exponentials
nor 2-variable Schanuel can refute `π^π ∈ ℤ` in arbitrary exponential fields). -/
theorem lock1_strongFourExp_insufficient_for_tet2_pi :
    ∀ (N : ℤ), 2 ≤ N →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ ((E (i_K * π_K) : Kˣ) : K) = -1 ∧ Transcendental ℚ π_K ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = (N : K) ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesStrongFourExp K E ∧
      SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
      SatisfiesLW K E ∧ SatisfiesAIL K E ∧
      SatisfiesSchanuelDefect K E 1 ∧ ¬ SatisfiesSchanuelDefect K E 0 ∧
      (∀ (n : ℕ), n ≤ 2 → ∀ (lam : Fin n → K), LinearIndependent ℚ lam →
        (n : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K))))) := by
  intro N hN
  obtain ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w, h0, hadd, hsurj, hi, hEiπ, hπ, hEℓ, hw0, hwstep,
    hwtop, hS4F, hS4, h4, h5, h6, -, hLW, hAIL, hT1, hT0, hUp2⟩ :=
    lock1_strongFourExp_insufficient_for_height_uniform_pi_tower 2 le_rfl N hN
  have htop : ((E (π_K * ℓ) : Kˣ) : K) = (N : K) := by
    have h1 := hwstep 0 (by omega)
    rw [hw0] at h1
    exact h1.trans hwtop
  exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, h0, hadd, hsurj, hi, hEiπ, hπ, hEℓ, htop,
    hS4F, hS4, h4, h5, h6, hLW, hAIL, hT1, hT0, hUp2⟩

/-- **Lock-1 Insufficiency for `^4 π ∉ ℤ` (`T_R5_4d`, cyclic kernel) & Sharpness of `n = 5`:**
For every `N ≥ 2`, there exists a countable algebraically closed exponential field `(K, E)` with
standard cyclic kernel `ker E = 2 i_K π_K ℤ` and `^4 π_K = N` satisfying
`Strong4EFull + Strong4E + 4E + 5E + 6E + LW + AIL + Defect-1` AND **zero-defect Schanuel for
every tuple of size `n ≤ 4`** (proving that `n = 4` Schanuel is insufficient for `^4 π ∉ ℤ` in
abstract exponential fields with cyclic kernel, so `n = 5` is sharp). -/
theorem lock1_strongFourExp_insufficient_for_tet4_pi_cyclic_kernel :
    ∀ (N : ℤ), 2 ≤ N →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
      (∀ x : K, E x = 1 ↔ ∃ k : ℤ, x = (k : K) * (2 * i_K * π_K)) ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesStrongFourExp K E ∧
      SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
      SatisfiesLWOverQBar K E ∧ SatisfiesLW K E ∧ SatisfiesAIL K E ∧
      SatisfiesSchanuelDefect K E 1 ∧ ¬ SatisfiesSchanuelDefect K E 0 ∧
      (∀ (n : ℕ), n ≤ 4 → ∀ (lam : Fin n → K), LinearIndependent ℚ lam →
        (n : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K))))) := by
  intro N hN
  obtain ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃, D₀, y, h0, hadd, hsurj, hy0, hy1, hy2, hy3,
    hy4, hE0, hE1, hE2, hE3, hE4, hi, hπ, hli, hspan, hker, hpred⟩ :=
    PiTower.FrozenRound3.frozen_T4_2 N hN
  have hpred' : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
      ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top :=
    fun V hV hle => (zilberPredim_round3_iff_round4 _ V le_top).1 (hpred V hV hle)
  have hrank : Module.finrank ℚ D₀ = 5 := finrank_span_eq_of_linearIndependent_subtype hli hspan
  have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
  have hUp4 : SatisfiesSchanuelPredimUpTo K E 4 :=
    satisfiesSchanuelPredimUpTo_of_predim_avoiding_subspace E D₀ (by omega) hpred'
  have hD₀ : D₀ ≠ ⊥ := ne_bot_of_linearIndependent_subtype hli
  have hS1 : SatisfiesSchanuelDefectSubspace K E 1 :=
    satisfiesSchanuelDefectSubspace_one_of_predim_avoiding E D₀ hD₀ hpred'
  have hT1 : SatisfiesSchanuelDefect K E 1 :=
    satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd hS1
  have hneg : ¬ ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) D₀ le_top :=
    PiTower.ExponentialFieldBarrier.w_t4_2_proper_subspace N K D₀ (fun d => E d.1)
      (by simpa using h0) (fun a b => hadd a b) i_K π_K ℓ w₂ w₃ y hy0 hy1 hy2 hy3 hy4
      hE0 hE1 hE2 hE3 hE4 hi hli hspan
  have hT0 : ¬ SatisfiesSchanuelDefect K E 0 := by
    intro h0def
    have hS0 := satisfiesSchanuelDefectSubspace_of_satisfiesSchanuelDefect h0def
    have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
    apply hneg
    unfold ZilberPredimNonnegOverQBar
    rw [← Module.finrank_eq_rank]
    simpa using hS0 D₀ inferInstance
  have hi0 : i_K ≠ 0 := by rintro rfl; norm_num at hi
  have hialg : IsAlgebraic ℚ i_K :=
    IsAlgebraic.of_pow (n := 2) two_pos (by rw [hi]; exact isAlgebraic_one.neg)
  have hLWQ : SatisfiesLWOverQBar K E :=
    satisfiesLWOverQBar_of_predim_avoiding_subspace E h0 hadd D₀
      ⟨y 0, (y 0).2, by rw [hy0]; exact transcendental_mul_of_isAlgebraic hialg hi0 hπ⟩ hpred'
  have hAIL : SatisfiesAIL K E :=
    satisfiesAIL_of_predim_avoiding_subspace E h0 hadd D₀
      ⟨y 1, (y 1).2, by rw [hE1]; exact hπ⟩ hpred'
  obtain ⟨-, -, -, -, h4, h5, h6⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  have hS4F : SatisfiesStrongFourExpFull K E := strongFourExpFull_of_ail h0 hadd hAIL
  rw [hy0] at hE0; rw [hy1] at hE1; rw [hy2] at hE2; rw [hy3] at hE3; rw [hy4] at hE4
  exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃, h0, hadd, hsurj, hi, hπ, hE0, hE1, hE2, hE3,
    hE4, hker, hS4F, satisfiesStrongFourExp_of_full hS4F, h4, h5, h6, hLWQ,
    satisfiesLW_of_satisfiesLWOverQBar hLWQ, hAIL, hT1, hT0,
    schanuelTuple_of_predimUpTo h0 hadd hUp4⟩

/-- **Lock-1 Uniform Rational-Base Insufficiency (`T_R5_4a`) & Sharpness of `n = 3` (`O2`):**
For every non-integer rational `r > 1` and every `N ≥ 2`, there exists a countable algebraically
closed exponential field `(K, E)` with cyclic kernel `τ ℤ` and `^4_λ r = N` satisfying
`Strong4EFull + Strong4E + 4E + 5E + 6E + LW + AIL + Defect-1` AND **zero-defect Schanuel for
every tuple of size `n ≤ 2`**! -/
theorem lock1_strongFourExp_insufficient_for_tet4_rat :
    ∀ r : ℚ, 1 < r → (¬ ∃ m : ℤ, r = (m : ℚ)) → ∀ N : ℤ, 2 ≤ N →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      Transcendental ℚ τ ∧ IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧ Transcendental ℚ γ ∧
      ((E lam : Kˣ) : K) = (r : K) ∧ ((E ((r : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesStrongFourExp K E ∧
      SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
      SatisfiesLWOverQBar K E ∧ SatisfiesLW K E ∧ SatisfiesAIL K E ∧
      SatisfiesSchanuelDefect K E 1 ∧ ¬ SatisfiesSchanuelDefect K E 0 ∧
      (∀ (n : ℕ), n ≤ 2 → ∀ (u : Fin n → K), LinearIndependent ℚ u →
        (n : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range u ∪ Set.range (fun i => ((E (u i) : Kˣ) : K))))) := by
  intro r hr hnint N hN
  obtain ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, T_r, t, h0, hadd, hsurj, hτ, hβ, hβirr, hγ, ht0,
    ht1, ht2, hE1, hE2, hE3, hE4, hli, hspan, hker, hpred⟩ :=
    PiTower.FrozenRound4.frozen_R4_1b r hr hnint N hN
  have hrank : Module.finrank ℚ T_r = 3 := finrank_span_eq_of_linearIndependent_subtype hli hspan
  have : FiniteDimensional ℚ T_r := Module.finite_of_finrank_pos (by omega)
  have hUp2 : SatisfiesSchanuelPredimUpTo K E 2 :=
    satisfiesSchanuelPredimUpTo_of_predim_avoiding_subspace E T_r (by omega) hpred
  have hD₀ : T_r ≠ ⊥ := ne_bot_of_linearIndependent_subtype hli
  have hS1 : SatisfiesSchanuelDefectSubspace K E 1 :=
    satisfiesSchanuelDefectSubspace_one_of_predim_avoiding E T_r hD₀ hpred
  have hT1 : SatisfiesSchanuelDefect K E 1 :=
    satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd hS1
  let lamt : Fin 3 → K := fun j => (t j : K)
  have hlit : LinearIndependent ℚ lamt := hli.map' T_r.subtype T_r.ker_subtype
  let g : Fin 2 → K := ![lam, γ]
  let G : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g)
  have hlamG : lam ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hγG : γ ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hmemAlg : ∀ z ∈ G, IsAlgebraic ↥G z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨z, hz⟩
  have hβG : IsAlgebraic ↥G β := hβ.tower_top ↥G
  have halg : ∀ x ∈ Set.range lamt ∪ Set.range (fun i => ((E (lamt i) : Kˣ) : K)),
      IsAlgebraic ↥G x := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · fin_cases j
      · change IsAlgebraic ↥G (t 0 : K); rw [ht0]; exact hmemAlg _ hlamG
      · change IsAlgebraic ↥G (t 1 : K); rw [ht1]; exact hβG.mul (hmemAlg _ hlamG)
      · change IsAlgebraic ↥G (t 2 : K); rw [ht2]; exact hmemAlg _ (G.mul_mem hγG hlamG)
    · fin_cases j
      · change IsAlgebraic ↥G ((E (t 0 : K) : Kˣ) : K)
        rw [ht0, hE1]; exact hmemAlg _ (SubfieldClass.ratCast_mem G r)
      · change IsAlgebraic ↥G ((E (t 1 : K) : Kˣ) : K)
        rw [ht1, hE3]; exact hmemAlg _ hγG
      · change IsAlgebraic ↥G ((E (t 2 : K) : Kˣ) : K)
        rw [ht2, hE4]; exact hmemAlg _ (G.intCast_mem N)
  have hT0 : ¬ SatisfiesSchanuelDefect K E 0 :=
    not_satisfiesSchanuelDefect_of_isAlgebraic E 0 lamt hlit g halg (by norm_num)
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    rw [h0, Units.val_one] at hE1
    have : r = 1 := by exact_mod_cast hE1.symm
    linarith
  have hanchor : ∃ d₁ ∈ T_r, Transcendental ℚ d₁ := by
    by_cases hlam : IsAlgebraic ℚ lam
    · exact ⟨t 2, (t 2).2, by rw [ht2, mul_comm]; exact transcendental_mul_of_isAlgebraic hlam hlam0 hγ⟩
    · exact ⟨t 0, (t 0).2, by rw [ht0]; exact hlam⟩
  have hLWQ : SatisfiesLWOverQBar K E :=
    satisfiesLWOverQBar_of_predim_avoiding_subspace E h0 hadd T_r hanchor hpred
  have hAIL : SatisfiesAIL K E :=
    satisfiesAIL_of_predim_avoiding_subspace E h0 hadd T_r
      ⟨t 1, (t 1).2, by rw [ht1, hE3]; exact hγ⟩ hpred
  obtain ⟨-, -, -, -, h4, h5, h6⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  have hS4F : SatisfiesStrongFourExpFull K E := strongFourExpFull_of_ail h0 hadd hAIL
  exact ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, h0, hadd, hsurj, hτ, hβ, hβirr, hγ, hE1, hE2, hE3,
    hE4, hker, hS4F, satisfiesStrongFourExp_of_full hS4F, h4, h5, h6, hLWQ,
    satisfiesLW_of_satisfiesLWOverQBar hLWQ, hAIL, hT1, hT0,
    schanuelTuple_of_predimUpTo h0 hadd hUp2⟩

/-- **Lock-1 Insufficiency for `^4(22/7) ∉ ℤ` (`T_R5_4b`):** concrete specialization of
`lock1_strongFourExp_insufficient_for_tet4_rat` to `r = 22 / 7`. -/
theorem lock1_strongFourExp_insufficient_for_tet4_22_div_7 (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      Transcendental ℚ τ ∧ IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧ Transcendental ℚ γ ∧
      ((E lam : Kˣ) : K) = (((22 : ℚ) / 7 : ℚ) : K) ∧
      ((E ((((22 : ℚ) / 7 : ℚ) : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesStrongFourExp K E ∧
      SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
      SatisfiesLWOverQBar K E ∧ SatisfiesLW K E ∧ SatisfiesAIL K E ∧
      SatisfiesSchanuelDefect K E 1 ∧ ¬ SatisfiesSchanuelDefect K E 0 ∧
      (∀ (n : ℕ), n ≤ 2 → ∀ (u : Fin n → K), LinearIndependent ℚ u →
        (n : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range u ∪ Set.range (fun i => ((E (u i) : Kˣ) : K))))) := by
  refine lock1_strongFourExp_insufficient_for_tet4_rat (22 / 7) (by norm_num) ?_ N hN
  rintro ⟨m, hm⟩
  have h1 : (22 : ℤ) = 7 * m := by
    have hq : (22 : ℚ) = (7 : ℚ) * (m : ℚ) := by linarith
    exact_mod_cast hq
  omega

end S2_Lock1Insufficiency

/-! ## Section 3: Concrete Complex `O3` Vacuum Obstructions for Ordinary Four Exponentials -/

section S3_FourExpVacuum

/-- Unconditional transcendence of `2 ^ √2` over `ℚ` (Gelfond–Schneider). -/
theorem transcendental_two_rpow_sqrt_two :
    Transcendental ℚ ((2 : ℝ) ^ Real.sqrt 2) := by
  have h2_alg : IsAlgebraic ℚ (2 : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))
  have hsqrt_alg : IsAlgebraic ℚ (Real.sqrt 2) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : ℚ[X] => p.coeff 2) h0
      simp at hc
    · simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact PiTower.gelfond_schneider_real 2 (Real.sqrt 2) (by norm_num) (by norm_num)
    h2_alg hsqrt_alg irrational_sqrt_two

/-- Complex lift: `((2 ^ √2 : ℝ) : ℂ)` is transcendental over `ℚ`. -/
theorem transcendental_two_rpow_sqrt_two_C :
    Transcendental ℚ (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) := by
  intro halg
  apply transcendental_two_rpow_sqrt_two
  rcases halg with ⟨p, hp, hpeval⟩
  refine ⟨p, hp, ?_⟩
  have hcomp : Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) p =
      ((Polynomial.aeval ((2 : ℝ) ^ Real.sqrt 2) p : ℝ) : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ)
      ((2 : ℝ) ^ Real.sqrt 2) p)
  rw [hcomp] at hpeval
  exact Complex.ofReal_eq_zero.mp hpeval

/-- Lifting real transcendence to `ℂ`. -/
private theorem transcendental_ofReal_C {x : ℝ} (hx : Transcendental ℚ x) :
    Transcendental ℚ ((x : ℝ) : ℂ) := by
  intro halg
  apply hx
  rcases halg with ⟨p, hp, hpeval⟩
  refine ⟨p, hp, ?_⟩
  have hcomp : Polynomial.aeval ((x : ℝ) : ℂ) p = ((Polynomial.aeval x p : ℝ) : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) x p)
  rw [hcomp] at hpeval
  exact Complex.ofReal_eq_zero.mp hpeval

/-- Unconditional `ℚ̄`-linear independence of `![(1 : ℂ), z]` for any transcendental `z : ℂ`. -/
theorem qbar_linIndep_one_pair_of_transcendental {z : ℂ} (hz : Transcendental ℚ z) :
    LinearIndependent ↥(algebraicClosure ℚ ℂ) ![(1 : ℂ), z] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℂ) + (g 1 : ℂ) * z = 0 := by
    simpa [Fin.sum_univ_two, Algebra.smul_def] using hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    have h1C : (g 1 : ℂ) ≠ 0 := fun h => h1 (Subtype.ext h)
    apply hz
    have hzeq : z = -((g 0 : ℂ) / (g 1 : ℂ)) := by
      field_simp [h1C]
      linear_combination hsum
    rw [hzeq]
    have ha0 : IsAlgebraic ℚ (g 0 : ℂ) := mem_algebraicClosure_iff.mp (g 0).2
    have ha1 : IsAlgebraic ℚ (g 1 : ℂ) := mem_algebraicClosure_iff.mp (g 1).2
    exact (ha0.mul ha1.inv).neg
  have hg0 : g 0 = 0 := by
    rw [hg1, ZeroMemClass.coe_zero, zero_mul, add_zero] at hsum
    exact Subtype.ext hsum
  intro i; fin_cases i
  · exact hg0
  · exact hg1

/-- Helper: `ℚ`-linear independence of `![1, t]` for irrational real `t`. -/
private theorem linIndep_one_irrational_C {t : ℝ} (ht : Irrational t) :
    LinearIndependent ℚ ![(1 : ℂ), (t : ℂ)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hre := congrArg Complex.re hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def,
    Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_one, Complex.zero_re] at hre
  have hg1 : g 1 = 0 := by
    by_contra h1
    have h1R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
    apply ht
    refine ⟨-(g 0 / g 1), ?_⟩
    push_cast; field_simp [h1R]; linarith
  have hg0 : g 0 = 0 := by
    rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hre
    exact Rat.cast_eq_zero.mp hre
  intro i; fin_cases i
  · exact hg0
  · exact hg1

private theorem linIndep_pair_mul_left_C {c y₁ y₂ : ℂ} (hc : c ≠ 0)
    (hy : LinearIndependent ℚ ![y₁, y₂]) : LinearIndependent ℚ ![c * y₁, c * y₂] := by
  have hker : LinearMap.ker (LinearMap.mulLeft ℚ c) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    exact mul_left_cancel₀ hc hab
  have h := hy.map' (LinearMap.mulLeft ℚ c) hker
  convert h using 1
  ext i; fin_cases i <;> rfl

/-- **Concrete `O3` Obstruction 1 (`π^π` Four-Exponentials Grid Is Unconditionally Vacuous):**
For `x = ![1, π]` and `y = ![log π, i]`, both pairs are `ℚ`-linearly independent, the four
exponentials are `(π, e^i, π^π, -1)`, and BOTH `(0, 0)` (`π`) and `(0, 1)` (`e^i`) are
unconditionally transcendental — so `FourExponentialsConjecture` yields zero constraint on `π^π`
even under `π^π ∈ ℚ`. -/
theorem o3_fourExp_pi_pow_pi_grid_vacuous :
    let x : Fin 2 → ℂ := ![(1 : ℂ), (Real.pi : ℂ)]
    let y : Fin 2 → ℂ := ![((Real.log Real.pi : ℝ) : ℂ), Complex.I]
    LinearIndependent ℚ x ∧ LinearIndependent ℚ y ∧
    Complex.exp (x 0 * y 0) = (Real.pi : ℂ) ∧
    Complex.exp (x 0 * y 1) = Complex.exp Complex.I ∧
    Complex.exp (x 1 * y 0) = ((Real.pi ^ Real.pi : ℝ) : ℂ) ∧
    Complex.exp (x 1 * y 1) = -1 ∧
    Transcendental ℚ (Complex.exp (x 0 * y 0)) ∧
    Transcendental ℚ (Complex.exp (x 0 * y 1)) := by
  intro x y
  have hx : LinearIndependent ℚ x := linIndep_one_irrational_C PiTower.transcendental_pi.irrational
  have hy : LinearIndependent ℚ y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) + (g 1 : ℂ) * Complex.I = 0 := by
      simpa [y, Fin.sum_univ_two, Rat.smul_def] using hg
    have him := congrArg Complex.im hsum
    have hre := congrArg Complex.re hsum
    simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
      Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one,
      Complex.zero_im, Complex.zero_re] at him hre
    have hg0 : g 0 = 0 :=
      Rat.cast_eq_zero.mp ((mul_eq_zero.mp hre).resolve_right PiTower.log_pi_ne_zero)
    have hg1 : g 1 = 0 := Rat.cast_eq_zero.mp him
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  have e00 : Complex.exp (x 0 * y 0) = (Real.pi : ℂ) := by
    simp only [x, y, Matrix.cons_val_zero, one_mul]
    rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
  have e01 : Complex.exp (x 0 * y 1) = Complex.exp Complex.I := by
    simp [x, y]
  have e10 : Complex.exp (x 1 * y 0) = ((Real.pi ^ Real.pi : ℝ) : ℂ) := by
    simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos Real.pi_pos, mul_comm]
  have e11 : Complex.exp (x 1 * y 1) = -1 := by
    simp only [x, y, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.exp_pi_mul_I]
  have htr00 : Transcendental ℚ (Complex.exp (x 0 * y 0)) := by
    rw [e00]; exact PiTower.transcendental_pi_C
  have htr01 : Transcendental ℚ (Complex.exp (x 0 * y 1)) := by
    rw [e01]
    have hI_alg : IsAlgebraic ℚ Complex.I :=
      IsAlgebraic.of_pow (n := 2) two_pos (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
    exact PiTower.transcendental_exp_of_isAlgebraic_ne_zero hI_alg Complex.I_ne_zero
  exact ⟨hx, hy, e00, e01, e10, e11, htr00, htr01⟩

/-- **Concrete `O3` Obstruction 2 (`(1, √2) × (log 2, √2 log 2)` Grid Is Unconditionally Vacuous):**
Both pairs are `ℚ`-linearly independent, the four exponentials are `(2, 2^{√2}, 2^{√2}, 4)`,
and the off-diagonal entries `2^{√2}` are unconditionally transcendental by Gelfond–Schneider. -/
theorem o3_fourExp_two_sqrt2_grid_vacuous :
    let x : Fin 2 → ℂ := ![(1 : ℂ), ((Real.sqrt 2 : ℝ) : ℂ)]
    let y : Fin 2 → ℂ := ![((Real.log 2 : ℝ) : ℂ), ((Real.sqrt 2 * Real.log 2 : ℝ) : ℂ)]
    LinearIndependent ℚ x ∧ LinearIndependent ℚ y ∧
    Complex.exp (x 0 * y 0) = (2 : ℂ) ∧
    Complex.exp (x 0 * y 1) = (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) ∧
    Complex.exp (x 1 * y 0) = (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) ∧
    Complex.exp (x 1 * y 1) = (4 : ℂ) ∧
    Transcendental ℚ (Complex.exp (x 0 * y 1)) := by
  intro x y
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hx : LinearIndependent ℚ x := linIndep_one_irrational_C irrational_sqrt_two
  have hy : LinearIndependent ℚ y := by
    have h1 := linIndep_pair_mul_left_C
      (c := ((Real.log 2 : ℝ) : ℂ)) (Complex.ofReal_ne_zero.mpr hlog2_ne) hx
    convert h1 using 1
    ext i; fin_cases i
    · simp [y]
    · change ((Real.sqrt 2 * Real.log 2 : ℝ) : ℂ) =
        ((Real.log 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)
      rw [Complex.ofReal_mul, mul_comm]
  have e00 : Complex.exp (x 0 * y 0) = (2 : ℂ) := by
    simp only [x, y, Matrix.cons_val_zero, one_mul]
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  have e01 : Complex.exp (x 0 * y 1) = (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) := by
    simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [← Complex.ofReal_exp, Real.rpow_def_of_pos (by norm_num), mul_comm]
  have e10 : Complex.exp (x 1 * y 0) = (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) := by
    simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos (by norm_num), mul_comm]
  have e11 : Complex.exp (x 1 * y 1) = (4 : ℂ) := by
    simp only [x, y, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
    have hsq : Real.sqrt 2 * (Real.sqrt 2 * Real.log 2) = (2 : ℕ) * Real.log 2 := by
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      push_cast; linear_combination Real.log 2 * hs
    rw [hsq, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  have htr : Transcendental ℚ (Complex.exp (x 0 * y 1)) := by
    rw [e01]; exact transcendental_two_rpow_sqrt_two_C
  exact ⟨hx, hy, e00, e01, e10, e11, htr⟩

/-- **Concrete `O3` Obstruction 3 (`2^{2^{√2}}` Grid `(1, 2^{√2}) × (log 2, √2 log 2)` Is Vacuous):**
Even when `2^{2^{√2}}` is placed directly into the `(1, 0)` slot of a `2 × 2` grid, entry `(0, 1)`
is `2^{√2}`, unconditionally transcendental by Gelfond–Schneider — so ordinary Four Exponentials
yields zero constraint on `2^{2^{√2}}`. -/
theorem o3_fourExp_two_tower_grid_vacuous :
    let x : Fin 2 → ℂ := ![(1 : ℂ), (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)]
    let y : Fin 2 → ℂ := ![((Real.log 2 : ℝ) : ℂ), ((Real.sqrt 2 * Real.log 2 : ℝ) : ℂ)]
    LinearIndependent ℚ x ∧ LinearIndependent ℚ y ∧
    Complex.exp (x 0 * y 0) = (2 : ℂ) ∧
    Complex.exp (x 0 * y 1) = (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) ∧
    Complex.exp (x 1 * y 0) = (((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) : ℝ) : ℂ) ∧
    Transcendental ℚ (Complex.exp (x 0 * y 1)) := by
  intro x y
  have hx : LinearIndependent ℚ x :=
    linIndep_one_irrational_C (transcendental_two_rpow_sqrt_two.irrational)
  have hy : LinearIndependent ℚ y := o3_fourExp_two_sqrt2_grid_vacuous.2.1
  have e00 : Complex.exp (x 0 * y 0) = (2 : ℂ) := o3_fourExp_two_sqrt2_grid_vacuous.2.2.1
  have e01 : Complex.exp (x 0 * y 1) = (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) :=
    o3_fourExp_two_sqrt2_grid_vacuous.2.2.2.1
  have e10 : Complex.exp (x 1 * y 0) = (((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) : ℝ) : ℂ) := by
    simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos (by norm_num)]
  have htr : Transcendental ℚ (Complex.exp (x 0 * y 1)) := by
    rw [e01]; exact transcendental_two_rpow_sqrt_two_C
  exact ⟨hx, hy, e00, e01, e10, htr⟩

/-- **Concrete `O3` Obstruction 4 (Uniform Rational-Base `^4 r` Grid Is Unconditionally Vacuous):**
For every non-integer rational `r > 1` (in particular `r = 22/7`), the `2 × 2` grid
`(1, ^3 r) × (log r, ^2 r · log r)` places `^4 r` in slot `(1, 0)`, yet slot `(0, 1)` is `^3 r`,
which is unconditionally transcendental by Gelfond–Schneider (`t1_1b`). -/
theorem o3_fourExp_rat_tower_grid_vacuous (r : ℚ) (hr : 1 < r)
    (hnonint : ¬ ∃ m : ℤ, r = (m : ℚ)) :
    let x : Fin 2 → ℂ := ![(1 : ℂ), ((PiTower.tetration (r : ℝ) 3 : ℝ) : ℂ)]
    let y : Fin 2 → ℂ :=
      ![((Real.log (r : ℝ) : ℝ) : ℂ), (((r : ℝ) ^ (r : ℝ) * Real.log (r : ℝ) : ℝ) : ℂ)]
    LinearIndependent ℚ x ∧ LinearIndependent ℚ y ∧
    Complex.exp (x 0 * y 0) = (r : ℂ) ∧
    Complex.exp (x 0 * y 1) = ((PiTower.tetration (r : ℝ) 3 : ℝ) : ℂ) ∧
    Complex.exp (x 1 * y 0) = ((PiTower.tetration (r : ℝ) 4 : ℝ) : ℂ) ∧
    Transcendental ℚ (Complex.exp (x 0 * y 1)) := by
  intro x y
  have hr_pos : (0 : ℚ) < r := lt_trans zero_lt_one hr
  have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := lt_trans zero_lt_one hr1_R
  have hlogr_ne : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hr1_R).ne'
  have htet3_tr : Transcendental ℚ (PiTower.tetration (r : ℝ) 3) := by
    rw [PiTower.tetration_three]
    exact PiTower.GelfondSchneiderCorollaries.t1_1b r hr_pos hnonint
  have hrr_irr : Irrational ((r : ℝ) ^ (r : ℝ)) :=
    PiTower.GelfondSchneiderCorollaries.t1_1a r hr_pos hnonint
  have hx : LinearIndependent ℚ x := linIndep_one_irrational_C htet3_tr.irrational
  have hy : LinearIndependent ℚ y := by
    have hbase : LinearIndependent ℚ ![(1 : ℂ), (((r : ℝ) ^ (r : ℝ) : ℝ) : ℂ)] :=
      linIndep_one_irrational_C hrr_irr
    have h1 := linIndep_pair_mul_left_C
      (c := ((Real.log (r : ℝ) : ℝ) : ℂ)) (Complex.ofReal_ne_zero.mpr hlogr_ne) hbase
    convert h1 using 1
    ext i; fin_cases i
    · simp [y]
    · change (((r : ℝ) ^ (r : ℝ) * Real.log (r : ℝ) : ℝ) : ℂ) =
        ((Real.log (r : ℝ) : ℝ) : ℂ) * (((r : ℝ) ^ (r : ℝ) : ℝ) : ℂ)
      rw [Complex.ofReal_mul, mul_comm]
  have e00 : Complex.exp (x 0 * y 0) = (r : ℂ) := by
    simp only [x, y, Matrix.cons_val_zero, one_mul]
    rw [← Complex.ofReal_exp, Real.exp_log hr_pos_R, Complex.ofReal_ratCast]
  have e01 : Complex.exp (x 0 * y 1) = ((PiTower.tetration (r : ℝ) 3 : ℝ) : ℂ) := by
    simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [← Complex.ofReal_exp, PiTower.tetration_three, mul_comm, ← Real.rpow_def_of_pos hr_pos_R]
  have e10 : Complex.exp (x 1 * y 0) = ((PiTower.tetration (r : ℝ) 4 : ℝ) : ℂ) := by
    simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, PiTower.tetration_exp_log hr_pos_R 3]
  have htr : Transcendental ℚ (Complex.exp (x 0 * y 1)) := by
    rw [e01]; exact transcendental_ofReal_C htet3_tr
  exact ⟨hx, hy, e00, e01, e10, htr⟩

/-- Positive conditional consequence of Strong Four Exponentials under `2^{2^{√2}} ∈ ℚ`:
while Strong Four Exponentials cannot contradict `2^{2^{√2}} = q` (Lock 1), applying it to
`x = ![1, 2^{√2}]` and `y = ![log 2, 1]` forces `2^{√2} ∉ qbarSpanLogs ℂ complexExpUnit`
(hence `exp(2^{√2} - β)` is transcendental for every algebraic `β`). -/
theorem strongFourExp_and_two_tower_rat_implies_not_mem_qbar_span_logs
    (hS4 : StrongFourExponentialsFullProp) {q : ℚ}
    (hq : (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) = (q : ℝ)) :
    (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) ∉ qbarSpanLogs ℂ complexExpUnit := by
  intro hmem
  have hα_pos : (0 : ℝ) < (2 : ℝ) ^ Real.sqrt 2 := Real.rpow_pos_of_pos (by norm_num) _
  have hq_pos_R : (0 : ℝ) < (q : ℝ) := by rw [← hq]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hlogq : ((2 : ℝ) ^ Real.sqrt 2) * Real.log 2 = Real.log (q : ℝ) := by
    have h1 := congrArg Real.log hq
    rw [Real.rpow_def_of_pos (by norm_num), Real.log_exp, mul_comm] at h1
    exact h1
  let x : Fin 2 → ℂ := ![(1 : ℂ), (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)]
  let y : Fin 2 → ℂ := ![((Real.log 2 : ℝ) : ℂ), (1 : ℂ)]
  have hx : LinearIndependent ↥(algebraicClosure ℚ ℂ) x :=
    qbar_linIndep_one_pair_of_transcendental transcendental_two_rpow_sqrt_two_C
  have hlog2_tr : Transcendental ℚ ((Real.log 2 : ℝ) : ℂ) :=
    transcendental_ofReal_C (by simpa using PiTower.transcendental_log_nat (N := 2) le_rfl)
  have hy : LinearIndependent ↥(algebraicClosure ℚ ℂ) y := by
    have hswap : LinearIndependent ↥(algebraicClosure ℚ ℂ) ![(1 : ℂ), ((Real.log 2 : ℝ) : ℂ)] :=
      qbar_linIndep_one_pair_of_transcendental hlog2_tr
    have h1 := hswap.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _)
    convert h1 using 1
    ext i; fin_cases i <;> rfl
  obtain ⟨i, j, hnot⟩ := hS4 x y hx hy
  apply hnot
  fin_cases i <;> fin_cases j
  · -- `1 * log 2 = log 2 ∈ logSet`
    change (1 : ℂ) * ((Real.log 2 : ℝ) : ℂ) ∈ qbarSpanLogs ℂ complexExpUnit
    rw [one_mul]
    refine Submodule.subset_span (Set.mem_insert_of_mem 1 ?_)
    change IsAlgebraic ℚ (Complex.exp ((Real.log 2 : ℝ) : ℂ))
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ))
  · -- `1 * 1 = 1 ∈ qbarSpanLogs`
    change (1 : ℂ) * (1 : ℂ) ∈ qbarSpanLogs ℂ complexExpUnit
    rw [mul_one]
    exact Submodule.subset_span (Set.mem_insert 1 _)
  · -- `2^{√2} * log 2 = log q ∈ logSet`
    change (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) * ((Real.log 2 : ℝ) : ℂ) ∈
      qbarSpanLogs ℂ complexExpUnit
    rw [← Complex.ofReal_mul, hlogq]
    refine Submodule.subset_span (Set.mem_insert_of_mem 1 ?_)
    change IsAlgebraic ℚ (Complex.exp ((Real.log (q : ℝ) : ℝ) : ℂ))
    rw [← Complex.ofReal_exp, Real.exp_log hq_pos_R, Complex.ofReal_ratCast]
    exact isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q
  · -- `2^{√2} * 1 = 2^{√2}`
    change (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) * (1 : ℂ) ∈ qbarSpanLogs ℂ complexExpUnit
    rwa [mul_one]

/-- Positive conditional consequence of Strong Four Exponentials under `π^π ∈ ℚ`:
applying `StrongFourExponentialsFullProp` to `x = ![i, log π]` and `y = ![π, 1]` forces
`log π ∉ qbarSpanLogs ℂ complexExpUnit`. -/
theorem strongFourExp_and_pi_pow_pi_rat_implies_log_pi_not_mem_qbar_span_logs
    (hS4 : StrongFourExponentialsFullProp) {q : ℚ}
    (hq : Real.pi ^ Real.pi = (q : ℝ)) :
    ((Real.log Real.pi : ℝ) : ℂ) ∉ qbarSpanLogs ℂ complexExpUnit := by
  intro hmem
  -- By `t1_2` (`a = 1`), `π^π ∈ ℚ` unconditionally forces `Transcendental ℚ (log π)`.
  have hlogpi_tr_R : Transcendental ℚ (Real.log Real.pi) := by
    intro halg
    have htr := PiTower.GelfondSchneiderCorollaries.t1_2 (1 : ℝ) one_ne_zero isAlgebraic_one halg
    rw [one_mul, hq] at htr
    exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q))
  have hlogpi_tr : Transcendental ℚ ((Real.log Real.pi : ℝ) : ℂ) :=
    transcendental_ofReal_C hlogpi_tr_R
  have hq_pos_R : (0 : ℝ) < (q : ℝ) := by rw [← hq]; exact Real.rpow_pos_of_pos Real.pi_pos _
  have hlogq : Real.pi * Real.log Real.pi = Real.log (q : ℝ) := by
    have h1 := congrArg Real.log hq
    rw [Real.rpow_def_of_pos Real.pi_pos, Real.log_exp, mul_comm] at h1
    exact h1
  let x : Fin 2 → ℂ := ![Complex.I, ((Real.log Real.pi : ℝ) : ℂ)]
  let y : Fin 2 → ℂ := ![(Real.pi : ℂ), (1 : ℂ)]
  have hx : LinearIndependent ↥(algebraicClosure ℚ ℂ) x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℂ) * Complex.I + (g 1 : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) = 0 := by
      simpa [x, Fin.sum_univ_two, Algebra.smul_def] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have h1C : (g 1 : ℂ) ≠ 0 := fun h => h1 (Subtype.ext h)
      apply hlogpi_tr
      have heq : ((Real.log Real.pi : ℝ) : ℂ) = -((g 0 : ℂ) * Complex.I / (g 1 : ℂ)) := by
        field_simp [h1C]; linear_combination hsum
      rw [heq]
      have hI_alg : IsAlgebraic ℚ Complex.I :=
        IsAlgebraic.of_pow (n := 2) two_pos (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
      have ha0 : IsAlgebraic ℚ (g 0 : ℂ) := mem_algebraicClosure_iff.mp (g 0).2
      have ha1 : IsAlgebraic ℚ (g 1 : ℂ) := mem_algebraicClosure_iff.mp (g 1).2
      exact ((ha0.mul hI_alg).mul ha1.inv).neg
    have hg0 : g 0 = 0 := by
      rw [hg1, ZeroMemClass.coe_zero, zero_mul, add_zero] at hsum
      exact Subtype.ext ((mul_eq_zero.mp hsum).resolve_right Complex.I_ne_zero)
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  have hy : LinearIndependent ↥(algebraicClosure ℚ ℂ) y := by
    have hswap := qbar_linIndep_one_pair_of_transcendental PiTower.transcendental_pi_C
    have h1 := hswap.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _)
    convert h1 using 1
    ext i; fin_cases i <;> rfl
  obtain ⟨i, j, hnot⟩ := hS4 x y hx hy
  apply hnot
  fin_cases i <;> fin_cases j
  · -- `i * π ∈ logSet`
    change Complex.I * (Real.pi : ℂ) ∈ qbarSpanLogs ℂ complexExpUnit
    refine Submodule.subset_span (Set.mem_insert_of_mem 1 ?_)
    change IsAlgebraic ℚ (Complex.exp (Complex.I * (Real.pi : ℂ)))
    rw [mul_comm, Complex.exp_pi_mul_I]
    exact isAlgebraic_one.neg
  · -- `i * 1 ∈ ℚ̄ · 1 ⊆ qbarSpanLogs`
    change Complex.I * (1 : ℂ) ∈ qbarSpanLogs ℂ complexExpUnit
    have hI_alg : IsAlgebraic ℚ Complex.I :=
      IsAlgebraic.of_pow (n := 2) two_pos (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
    let iQ : ↥(algebraicClosure ℚ ℂ) := ⟨Complex.I, mem_algebraicClosure_iff.mpr hI_alg⟩
    have hsmul : iQ • (1 : ℂ) = Complex.I * 1 := rfl
    rw [← hsmul]
    exact Submodule.smul_mem _ iQ (Submodule.subset_span (Set.mem_insert 1 _))
  · -- `log π * π = log q ∈ logSet`
    change ((Real.log Real.pi : ℝ) : ℂ) * (Real.pi : ℂ) ∈ qbarSpanLogs ℂ complexExpUnit
    rw [← Complex.ofReal_mul, mul_comm, hlogq]
    refine Submodule.subset_span (Set.mem_insert_of_mem 1 ?_)
    change IsAlgebraic ℚ (Complex.exp ((Real.log (q : ℝ) : ℝ) : ℂ))
    rw [← Complex.ofReal_exp, Real.exp_log hq_pos_R, Complex.ofReal_ratCast]
    exact isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q
  · -- `log π * 1 = log π`
    change ((Real.log Real.pi : ℝ) : ℂ) * (1 : ℂ) ∈ qbarSpanLogs ℂ complexExpUnit
    rwa [mul_one]

end S3_FourExpVacuum

/-! ## Section 4: Real vs Complex `n`-Variable Schanuel Hierarchy & Prime-Log Rank Monotonicity -/

section S4_SchanuelHierarchy

/-- Pointwise real Schanuel inequality on a single real tuple `z : Fin n → ℝ`. -/
def RealSchanuelAt {n : ℕ} (z : Fin n → ℝ) : Prop :=
  LinearIndependent ℚ z →
  (n : Cardinal) ≤
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Real.exp ∘ z)))

/-- Real `n`-variable Schanuel hypothesis (zero complex periods required). -/
def RealSchanuelProp (n : ℕ) : Prop :=
  ∀ z : Fin n → ℝ, RealSchanuelAt z

/-- Complex `n`-variable Schanuel hypothesis. -/
def ComplexSchanuelProp (n : ℕ) : Prop :=
  ∀ z : Fin n → ℂ, PiTower.SchanuelAt z

/-- Unconditional `ℚ`-linear independence of the logarithms of the first `m` prime numbers
(via unique prime factorization). -/
theorem linearIndependent_log_primes (m : ℕ) :
    LinearIndependent ℚ (fun k : Fin m => Real.log ((Nat.nth Nat.Prime k : ℕ) : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let p : Fin m → ℕ := fun k => Nat.nth Nat.Prime k
  have hp_prime : ∀ k : Fin m, Nat.Prime (p k) := fun k =>
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  have hp_inj : Function.Injective p := fun i j hij =>
    Fin.ext ((Nat.nth_injective Nat.infinite_setOfPred_prime) hij)
  -- Clear denominators to integers `a k = D * g k`.
  let D : ℕ := ∏ k : Fin m, (g k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ => (g k).pos
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let a : Fin m → ℤ := fun k =>
    (g k).num * (∏ j ∈ Finset.univ.erase k, ((g j).den : ℤ))
  have ha_cast : ∀ k : Fin m, (a k : ℝ) = (D : ℝ) * (g k : ℝ) := by
    intro k
    have hD_split : (D : ℝ) = ((g k).den : ℝ) * ∏ j ∈ Finset.univ.erase k, ((g j).den : ℝ) := by
      simp only [D, Nat.cast_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin m => ((g j).den : ℝ)) (Finset.mem_univ k)]
    have hrat : ((g k).den : ℝ) * (g k : ℝ) = ((g k).num : ℝ) := by
      exact_mod_cast Rat.den_mul_eq_num (g k)
    simp only [a, Int.cast_mul, Int.cast_prod, Int.cast_natCast, hD_split]
    calc ((g k).num : ℝ) * ∏ j ∈ Finset.univ.erase k, ((g j).den : ℝ)
        = (((g k).den : ℝ) * (g k : ℝ)) * ∏ j ∈ Finset.univ.erase k, ((g j).den : ℝ) := by
          rw [hrat]
      _ = ((g k).den : ℝ) * (∏ j ∈ Finset.univ.erase k, ((g j).den : ℝ)) * (g k : ℝ) := by ring
  have hsum_int : ∑ k : Fin m, (a k : ℝ) * Real.log (p k : ℝ) = 0 := by
    have hmul := congrArg (fun x : ℝ => (D : ℝ) * x) hg
    rw [Finset.mul_sum, mul_zero] at hmul
    refine (Finset.sum_congr rfl fun k _ => ?_).trans hmul
    rw [ha_cast k, Rat.smul_def, mul_assoc]
  -- Split positive and negative exponents into natural numbers `pos k` and `neg k`.
  let pos : Fin m → ℕ := fun k => (a k).toNat
  let neg : Fin m → ℕ := fun k => (-a k).toNat
  have ha_diff : ∀ k : Fin m, (a k : ℝ) = (pos k : ℝ) - (neg k : ℝ) := by
    intro k
    by_cases h0 : 0 ≤ a k
    · have hp : (pos k : ℤ) = a k := Int.toNat_of_nonneg h0
      have hn : neg k = 0 := Int.toNat_of_nonpos (by omega)
      simp only [hn, Nat.cast_zero, sub_zero]
      exact_mod_cast hp.symm
    · have hp : pos k = 0 := Int.toNat_of_nonpos (by omega)
      have hn : (neg k : ℤ) = -a k := Int.toNat_of_nonneg (by omega)
      simp only [hp, Nat.cast_zero, zero_sub]
      have hnegR : (neg k : ℝ) = -(a k : ℝ) := by exact_mod_cast hn
      linarith
  have hlog_eq :
      ∑ k : Fin m, (pos k : ℝ) * Real.log (p k : ℝ) =
        ∑ k : Fin m, (neg k : ℝ) * Real.log (p k : ℝ) := by
    have hsub : ∑ k : Fin m, ((pos k : ℝ) * Real.log (p k : ℝ) - (neg k : ℝ) * Real.log (p k : ℝ)) = 0 := by
      refine (Finset.sum_congr rfl fun k _ => ?_).trans hsum_int
      rw [ha_diff k]; ring
    rw [Finset.sum_sub_distrib] at hsub
    exact sub_eq_zero.mp hsub
  have hexp_eq :
      (∏ k : Fin m, ((p k : ℝ) ^ pos k)) = (∏ k : Fin m, ((p k : ℝ) ^ neg k)) := by
    have h := congrArg Real.exp hlog_eq
    rw [Real.exp_sum, Real.exp_sum] at h
    have hterm : ∀ (e : Fin m → ℕ) (k : Fin m),
        Real.exp ((e k : ℝ) * Real.log (p k : ℝ)) = (p k : ℝ) ^ e k := fun e k => by
      rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr (hp_prime k).pos)]
    simpa [hterm] using h
  have hnat_eq : (∏ k : Fin m, p k ^ pos k) = (∏ k : Fin m, p k ^ neg k) := by
    exact_mod_cast hexp_eq
  -- Compare `p k`-adic valuations on both sides!
  have hsum_apply : ∀ (s : Finset (Fin m)) (f : Fin m → ℕ →₀ ℕ) (x : ℕ),
      (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x := by
    intro s f x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat _ => simp [Finset.sum_insert hat]
  have hval_prod : ∀ (e : Fin m → ℕ) (k : Fin m),
      (∏ j : Fin m, p j ^ e j).factorization (p k) = e k := by
    intro e k
    have hne : ∀ j ∈ (Finset.univ : Finset (Fin m)), p j ^ e j ≠ 0 :=
      fun j _ => pow_ne_zero _ (hp_prime j).ne_zero
    rw [Nat.factorization_prod hne, hsum_apply]
    rw [Finset.sum_eq_single k]
    · simp [(hp_prime k).factorization_self]
    · intro j _ hjk
      have hne_p : p k ≠ p j := fun heq => hjk (hp_inj heq.symm)
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        (hp_prime j).factorization, Finsupp.single_eq_of_ne hne_p, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  intro k
  have heq_e : pos k = neg k := by
    have h1 := congrArg (fun N : ℕ => N.factorization (p k)) hnat_eq
    rw [hval_prod pos k, hval_prod neg k] at h1
    exact h1
  have ha0 : (a k : ℝ) = 0 := by rw [ha_diff k, heq_e, sub_self]
  rw [ha_cast k] at ha0
  exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp ha0).resolve_left hD_ne)

private theorem finrank_span_range_le_fin {E : Type*} [AddCommGroup E] [Module ℚ E]
    {m : ℕ} (f : Fin m → E) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range f)) ≤ m := by
  classical
  calc Module.finrank ℚ (Submodule.span ℚ (Set.range f))
      ≤ (Set.range f).toFinset.card := finrank_span_le_card (Set.range f)
    _ = Fintype.card (Set.range f) := Set.toFinset_card _
    _ ≤ Fintype.card (Fin m) := Fintype.card_range_le f
    _ = m := Fintype.card_fin m

/-- For any finite tuple `z : Fin n → ℝ`, there exists a prime `p` with
`Real.log p ∉ Submodule.span ℚ (Set.range z)`. -/
theorem exists_prime_log_not_mem_span_real {n : ℕ} (z : Fin n → ℝ) :
    ∃ p : ℕ, Nat.Prime p ∧ Real.log (p : ℝ) ∉ Submodule.span ℚ (Set.range z) := by
  by_contra hall
  push Not at hall
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range z)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range z)
  have hfin_le : Module.finrank ℚ V ≤ n := finrank_span_range_le_fin z
  let lp : Fin (n + 1) → ℝ := fun k => Real.log ((Nat.nth Nat.Prime k : ℕ) : ℝ)
  have hlp_li : LinearIndependent ℚ lp := linearIndependent_log_primes (n + 1)
  have hlp_mem : ∀ k : Fin (n + 1), lp k ∈ V := fun k =>
    hall (Nat.nth Nat.Prime k) (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k)
  let lpV : Fin (n + 1) → V := fun k => ⟨lp k, hlp_mem k⟩
  have hlpV_li : LinearIndependent ℚ lpV := LinearIndependent.of_comp V.subtype hlp_li
  have hcard_le := hlpV_li.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard_le
  omega

/-- For any finite tuple `z : Fin n → ℂ`, there exists a prime `p` with
`((Real.log p : ℝ) : ℂ) ∉ Submodule.span ℚ (Set.range z)`. -/
theorem exists_prime_log_not_mem_span_complex {n : ℕ} (z : Fin n → ℂ) :
    ∃ p : ℕ, Nat.Prime p ∧ ((Real.log (p : ℝ) : ℝ) : ℂ) ∉ Submodule.span ℚ (Set.range z) := by
  by_contra hall
  push Not at hall
  let V : Submodule ℚ ℂ := Submodule.span ℚ (Set.range z)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range z)
  have hfin_le : Module.finrank ℚ V ≤ n := finrank_span_range_le_fin z
  let lp : Fin (n + 1) → ℂ := fun k => ((Real.log ((Nat.nth Nat.Prime k : ℕ) : ℝ) : ℝ) : ℂ)
  have hlp_li : LinearIndependent ℚ lp :=
    PiTower.CoupledComplexTowerRank4.linearIndependent_ofReal (linearIndependent_log_primes (n + 1))
  have hlp_mem : ∀ k : Fin (n + 1), lp k ∈ V := fun k =>
    hall (Nat.nth Nat.Prime k) (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k)
  let lpV : Fin (n + 1) → V := fun k => ⟨lp k, hlp_mem k⟩
  have hlpV_li : LinearIndependent ℚ lpV := LinearIndependent.of_comp V.subtype hlp_li
  have hcard_le := hlpV_li.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard_le
  omega

/-- Helper: adjoining one element `w` increases `Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S)` by at most `1`. -/
theorem trdeg_adjoin_insert_le_add_one {K : Type*} [Field K] [CharZero K] (w : K) (S : Set K) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert w S)) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) + 1 := by
  let B := IntermediateField.adjoin ℚ S
  let L := IntermediateField.adjoin ℚ (insert w S)
  have hBL : B ≤ L := IntermediateField.adjoin.mono ℚ _ _ (Set.subset_insert w S)
  let ι : B →ₐ[ℚ] L := IntermediateField.inclusion hBL
  let _ : Algebra B L := ι.toAlgebra
  have _ : IsScalarTower ℚ B L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FaithfulSMul B L :=
    (faithfulSMul_iff_algebraMap_injective B L).mpr (IntermediateField.inclusion_injective hBL)
  have hadd := trdeg_add_eq (A := L) ℚ B
  have hwL : w ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert w S)
  let wL : L := ⟨w, hwL⟩
  have htop : IntermediateField.adjoin B ({wL} : Set L) = ⊤ := by
    ext ⟨y, hy⟩
    simp only [IntermediateField.mem_top, iff_true]
    have hsub : L ≤ ((IntermediateField.adjoin B ({wL} : Set L)).restrictScalars ℚ).map L.val := by
      rw [IntermediateField.adjoin_le_iff]
      intro u hu
      rcases hu with rfl | huS
      · exact ⟨wL, IntermediateField.subset_adjoin B _ (Set.mem_singleton wL), rfl⟩
      · exact ⟨ι ⟨u, IntermediateField.subset_adjoin ℚ S huS⟩,
          IntermediateField.algebraMap_mem _ (⟨u, IntermediateField.subset_adjoin ℚ S huS⟩ : B),
          rfl⟩
    obtain ⟨z, hz, hzy⟩ := hsub hy
    have : z = ⟨y, hy⟩ := Subtype.ext hzy
    rwa [← this]
  have halg : Algebra.IsAlgebraic (Algebra.adjoin B ({wL} : Set L)) L := by
    constructor
    intro x
    have hx : x ∈ IntermediateField.adjoin B ({wL} : Set L) := by rw [htop]; trivial
    rw [IntermediateField.mem_adjoin_iff_div] at hx
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    by_cases hb0 : b = 0
    · simp [hb0, isAlgebraic_zero]
    · have ha_alg : IsAlgebraic (Algebra.adjoin B ({wL} : Set L)) a :=
        isAlgebraic_algebraMap (R := Algebra.adjoin B ({wL} : Set L)) (A := L) ⟨a, ha⟩
      have hbinv_alg : IsAlgebraic (Algebra.adjoin B ({wL} : Set L)) b⁻¹ := by
        refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - 1, ?_, ?_⟩
        · intro h0
          have h1 := congrArg (fun p : Polynomial (Algebra.adjoin B ({wL} : Set L)) => p.coeff 0) h0
          simp at h1
        · simp [hb0]
      simpa [div_eq_mul_inv] using ha_alg.mul hbinv_alg
  have htr_le1 : Algebra.trdeg B L ≤ 1 :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk B ({wL} : Set L)).trans (by simp)
  rw [← hadd]
  gcongr

/-- Helper: prepending a vector outside `span_ℚ (range z)` preserves `ℚ`-linear independence. -/
private theorem linearIndependent_cons_of_not_mem_span {V : Type*} [AddCommGroup V] [Module ℚ V]
    {n : ℕ} {w : V} {z : Fin n → V}
    (hz : LinearIndependent ℚ z) (hnot : w ∉ Submodule.span ℚ (Set.range z)) :
    LinearIndependent ℚ (Fin.cons w z) := by
  rw [Fintype.linearIndependent_iff] at hz ⊢
  intro g hg
  rw [Fin.sum_univ_succ] at hg
  simp only [Fin.cons_zero, Fin.cons_succ] at hg
  have hg0 : g 0 = 0 := by
    by_contra h0
    apply hnot
    have hw_eq : w = ∑ j : Fin n, (-(g j.succ / g 0)) • z j := by
      have h1 : g 0 • w = -(∑ j : Fin n, g j.succ • z j) := eq_neg_of_add_eq_zero_left hg
      have h2 := congrArg (fun x : V => (g 0)⁻¹ • x) h1
      simp only [smul_smul, inv_mul_cancel₀ h0, one_smul, smul_neg, Finset.smul_sum] at h2
      rw [h2, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← neg_smul, div_eq_inv_mul, mul_comm (g 0)⁻¹]
    rw [hw_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [hg0, zero_smul, zero_add] at hg
  have htail := hz (fun j => g j.succ) hg
  intro i
  exact Fin.cases hg0 htail i

/-- Cardinal cancellation for `+ 1` on finite naturals: `(n + 1 : Cardinal) ≤ T + 1 → (n : Cardinal) ≤ T`. -/
private theorem cardinal_le_of_add_one_le_add_one {n : ℕ} {T : Cardinal}
    (h : ((n + 1 : ℕ) : Cardinal) ≤ T + 1) : (n : Cardinal) ≤ T := by
  by_cases hfin : T < Cardinal.aleph0
  · obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.mp hfin
    have hnat : n + 1 ≤ m + 1 := by exact_mod_cast h
    exact_mod_cast (show n ≤ m by omega)
  · have hge : Cardinal.aleph0 ≤ T := le_of_not_gt hfin
    exact (Cardinal.natCast_lt_aleph0 (n := n)).le.trans hge

/-- **Real Schanuel Rank Monotonicity (`n + 1 → n`, hence `m ≤ n`):**
Adjoining a prime logarithm `log p ∉ span_ℚ (range z)` increases `trdeg` by at most `1`
(since `exp(log p) = p ∈ ℚ`), so `RealSchanuelProp (n + 1) → RealSchanuelProp n`. -/
theorem realSchanuel_pred {n : ℕ} (hS : RealSchanuelProp (n + 1)) : RealSchanuelProp n := by
  intro z hz
  obtain ⟨p, hp, hnot⟩ := exists_prime_log_not_mem_span_real z
  let z' : Fin (n + 1) → ℝ := Fin.cons (Real.log (p : ℝ)) z
  have hz' : LinearIndependent ℚ z' := linearIndependent_cons_of_not_mem_span hz hnot
  have htr := hS z' hz'
  let S : Set ℝ := Set.range z ∪ Set.range (Real.exp ∘ z)
  have hsub : IntermediateField.adjoin ℚ (Set.range z' ∪ Set.range (Real.exp ∘ z')) ≤
      IntermediateField.adjoin ℚ (insert (Real.log (p : ℝ)) S) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Or.inl ⟨j, rfl⟩))
    · simp only [Function.comp_apply]
      refine Fin.cases ?_ (fun j => ?_) i
      · change Real.exp (Real.log (p : ℝ)) ∈ _
        rw [Real.exp_log (Nat.cast_pos.mpr hp.pos)]
        exact (IntermediateField.adjoin ℚ _).natCast_mem p
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩))
  have hmono := trdeg_le_of_injective (IntermediateField.inclusion hsub)
    (IntermediateField.inclusion_injective hsub)
  have hle : ((n + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) + 1 :=
    htr.trans (hmono.trans (trdeg_adjoin_insert_le_add_one (Real.log (p : ℝ)) S))
  exact cardinal_le_of_add_one_le_add_one hle

/-- **Real Schanuel Antitonicity:** `m ≤ n → RealSchanuelProp n → RealSchanuelProp m`. -/
theorem realSchanuel_antitone {m n : ℕ} (hmn : m ≤ n) (hS : RealSchanuelProp n) :
    RealSchanuelProp m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simpa using hS
  | succ k ih => exact ih (realSchanuel_pred hS)

/-- **Complex Schanuel Rank Monotonicity (`n + 1 → n`):**
`ComplexSchanuelProp (n + 1) → ComplexSchanuelProp n`. -/
theorem complexSchanuel_pred {n : ℕ} (hS : ComplexSchanuelProp (n + 1)) : ComplexSchanuelProp n := by
  intro z hz
  obtain ⟨p, hp, hnot⟩ := exists_prime_log_not_mem_span_complex z
  let w : ℂ := ((Real.log (p : ℝ) : ℝ) : ℂ)
  let z' : Fin (n + 1) → ℂ := Fin.cons w z
  have hz' : LinearIndependent ℚ z' := linearIndependent_cons_of_not_mem_span hz hnot
  have htr := hS z' hz'
  let S : Set ℂ := Set.range z ∪ Set.range (Complex.exp ∘ z)
  have hsub : IntermediateField.adjoin ℚ (Set.range z' ∪ Set.range (Complex.exp ∘ z')) ≤
      IntermediateField.adjoin ℚ (insert w S) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Or.inl ⟨j, rfl⟩))
    · simp only [Function.comp_apply]
      refine Fin.cases ?_ (fun j => ?_) i
      · change Complex.exp w ∈ _
        rw [show Complex.exp w = (p : ℂ) by
          dsimp only [w]
          rw [← Complex.ofReal_exp, Real.exp_log (Nat.cast_pos.mpr hp.pos), Complex.ofReal_natCast]]
        exact (IntermediateField.adjoin ℚ _).natCast_mem p
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩))
  have hmono := trdeg_le_of_injective (IntermediateField.inclusion hsub)
    (IntermediateField.inclusion_injective hsub)
  have hle : ((n + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) + 1 :=
    htr.trans (hmono.trans (trdeg_adjoin_insert_le_add_one w S))
  exact cardinal_le_of_add_one_le_add_one hle

/-- **Complex Schanuel Antitonicity:** `m ≤ n → ComplexSchanuelProp n → ComplexSchanuelProp m`. -/
theorem complexSchanuel_antitone {m n : ℕ} (hmn : m ≤ n) (hS : ComplexSchanuelProp n) :
    ComplexSchanuelProp m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simpa using hS
  | succ k ih => exact ih (complexSchanuel_pred hS)

/-- **Complex ⇒ Real Schanuel Bridge:** `ComplexSchanuelProp n → RealSchanuelProp n`. -/
theorem realSchanuel_of_complexSchanuel {n : ℕ} (hS : ComplexSchanuelProp n) :
    RealSchanuelProp n := by
  intro z hz
  let zC : Fin n → ℂ := fun i => ((z i : ℝ) : ℂ)
  have hzC : LinearIndependent ℚ zC :=
    PiTower.CoupledComplexTowerRank4.linearIndependent_ofReal hz
  have htrC := hS zC hzC
  let LR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Real.exp ∘ z))
  let LC : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range zC ∪ Set.range (Complex.exp ∘ zC))
  let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hι_inj : Function.Injective ι := Complex.ofReal_injective
  have hmap : LC ≤ LR.map ι := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨z i, IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩), rfl⟩
    · refine ⟨Real.exp (z i), IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩), ?_⟩
      change ((Real.exp (z i) : ℝ) : ℂ) = Complex.exp ((z i : ℝ) : ℂ)
      exact Complex.ofReal_exp (z i)
  let ψ : ↥LC →ₐ[ℚ] ↥LR := (LR.equivMap ι).symm.toAlgHom.comp (IntermediateField.inclusion hmap)
  have hψ_inj : Function.Injective ψ :=
    (LR.equivMap ι).symm.injective.comp (IntermediateField.inclusion_injective hmap)
  exact htrC.trans (trdeg_le_of_injective ψ hψ_inj)

end S4_SchanuelHierarchy

/-! ## Section 5: Exact Minimal `n`-Tuple Zero-Defect Reductions for `2^{2^{√2}}`, `^4 r`, `π^π`, & `^4 π` -/

section S5_MinimalRankReductions

/-! ### 5A: `2^{2^{√2}}` & `T_R5_4c` — Exact Minimal Rank `n = 3` (Real, Zero `iπ`) -/

/-- The `N`-free real 3-tuple `![log 2, √2 · log 2, 2^{√2} · log 2]` for `2^{2^{√2}}`. -/
noncomputable def twoTowerSqrt2Exponents : Fin 3 → ℝ :=
  ![Real.log 2, Real.sqrt 2 * Real.log 2, ((2 : ℝ) ^ Real.sqrt 2) * Real.log 2]

/-- **Unconditional `ℚ`-linear independence** of `![log 2, √2 · log 2, 2^{√2} · log 2]`
(uses `transcendental_two_rpow_sqrt_two` from Gelfond–Schneider and `irrational_sqrt_two`). -/
theorem linIndep_twoTowerSqrt2Exponents : LinearIndependent ℚ twoTowerSqrt2Exponents := by
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hbase : LinearIndependent ℚ ![(1 : ℝ), Real.sqrt 2, (2 : ℝ) ^ Real.sqrt 2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) + (g 1 : ℝ) * Real.sqrt 2 + (g 2 : ℝ) * ((2 : ℝ) ^ Real.sqrt 2) = 0 := by
      simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
    have hg2 : g 2 = 0 := by
      by_contra h2
      have h2R : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h2
      apply transcendental_two_rpow_sqrt_two
      have heq : (2 : ℝ) ^ Real.sqrt 2 = -((g 0 : ℝ) + (g 1 : ℝ) * Real.sqrt 2) * (g 2 : ℝ)⁻¹ := by
        field_simp [h2R]; linarith
      rw [heq]
      have ha0 : IsAlgebraic ℚ (g 0 : ℝ) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (g 0))
      have ha1 : IsAlgebraic ℚ (g 1 : ℝ) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (g 1))
      have ha2 : IsAlgebraic ℚ (g 2 : ℝ) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (g 2))
      have hsqrt : IsAlgebraic ℚ (Real.sqrt 2) :=
        IsAlgebraic.of_pow (n := 2) two_pos (by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))
      exact ((ha0.add (ha1.mul hsqrt)).neg).mul ha2.inv
    have hsum01 : (g 0 : ℝ) + (g 1 : ℝ) * Real.sqrt 2 = 0 := by
      rw [hg2, Rat.cast_zero, zero_mul, add_zero] at hsum; exact hsum
    have hg1 : g 1 = 0 := by
      by_contra h1
      have h1R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
      apply irrational_sqrt_two
      refine ⟨-(g 0 / g 1), ?_⟩
      push_cast; field_simp [h1R]; linarith
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hsum01
      exact Rat.cast_eq_zero.mp hsum01
    intro i; fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  have hmul := PiTower.CoupledComplexTowerRank4.linearIndependent_mul_right_real hbase hlog2_ne
  convert hmul using 1
  ext i; fin_cases i <;> simp [twoTowerSqrt2Exponents]

/-- Unconditional corollary under `2^{2^{√2}} = q ∈ ℚ`:
`![log 2, √2 · log 2, log q]` is `ℚ`-linearly independent. -/
theorem linIndep_twoTowerSqrt2_log_q {q : ℚ}
    (hq : (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) = (q : ℝ)) :
    LinearIndependent ℚ ![Real.log 2, Real.sqrt 2 * Real.log 2, Real.log (q : ℝ)] := by
  have hlogq : ((2 : ℝ) ^ Real.sqrt 2) * Real.log 2 = Real.log (q : ℝ) := by
    have h1 := congrArg Real.log hq
    rw [Real.rpow_def_of_pos (by norm_num), Real.log_exp, mul_comm] at h1
    exact h1
  convert linIndep_twoTowerSqrt2Exponents using 1
  ext i; fin_cases i
  · rfl
  · rfl
  · exact hlogq.symm

/-- Unconditional upper bound: if `2^{2^{√2}}` is algebraic over `ℚ`, then the 6-element real
Schanuel field of `twoTowerSqrt2Exponents` has `trdeg_ℚ ≤ 2`. -/
theorem trdeg_twoTowerSqrt2_le_two_of_alg
    (halg : IsAlgebraic ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))) :
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range twoTowerSqrt2Exponents ∪ Set.range (Real.exp ∘ twoTowerSqrt2Exponents))) ≤
      ((2 : ℕ) : Cardinal) := by
  let y : Fin 2 → ℝ := ![Real.log 2, (2 : ℝ) ^ Real.sqrt 2]
  let β : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)
  let L := IntermediateField.adjoin ℚ (insert (Real.sqrt 2) (insert β (Set.range y)))
  have hsqrt_mem : Real.sqrt 2 ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hβ_mem : β ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hlog2_mem : Real.log 2 ∈ L :=
    IntermediateField.subset_adjoin ℚ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩))
  have hα_mem : (2 : ℝ) ^ Real.sqrt 2 ∈ L :=
    IntermediateField.subset_adjoin ℚ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩))
  have hsub : IntermediateField.adjoin ℚ
      (Set.range twoTowerSqrt2Exponents ∪ Set.range (Real.exp ∘ twoTowerSqrt2Exponents)) ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hlog2_mem
      · exact L.mul_mem hsqrt_mem hlog2_mem
      · exact L.mul_mem hα_mem hlog2_mem
    · simp only [Function.comp_apply]
      fin_cases i
      · change Real.exp (Real.log 2) ∈ L
        rw [Real.exp_log (by norm_num)]
        exact L.natCast_mem 2
      · change Real.exp (Real.sqrt 2 * Real.log 2) ∈ L
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num)]
        exact hα_mem
      · change Real.exp (((2 : ℝ) ^ Real.sqrt 2) * Real.log 2) ∈ L
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num)]
        exact hβ_mem
  have hmono := trdeg_le_of_injective (IntermediateField.inclusion hsub)
    (IntermediateField.inclusion_injective hsub)
  have hsqrt_alg : IsAlgebraic ℚ (Real.sqrt 2) :=
    IsAlgebraic.of_pow (n := 2) two_pos (by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))
  exact hmono.trans
    ((PiTower.RationalTowers.trdeg_adjoin_insert_le_of_isAlgebraic hsqrt_alg _).trans
      ((PiTower.RationalTowers.trdeg_adjoin_insert_le_of_isAlgebraic halg _).trans
        (PiTower.RationalTowers.trdeg_adjoin_range_real_le y)))

/-- **Minimal Pointwise Reduction for `2^{2^{√2}}` (`restatement (conditional)`):**
The single real 3-tuple Schanuel bound `RealSchanuelAt twoTowerSqrt2Exponents` (`n = 3`, zero `iπ`)
implies `Transcendental ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))`. -/
theorem realSchanuelAt3_implies_transcendental_two_tower_sqrt2
    (hS3 : RealSchanuelAt twoTowerSqrt2Exponents) :
    Transcendental ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) := by
  intro halg
  have hge3 := hS3 linIndep_twoTowerSqrt2Exponents
  have hle2 := trdeg_twoTowerSqrt2_le_two_of_alg halg
  have h32 : (3 : ℕ) ≤ 2 := by exact_mod_cast (hge3.trans hle2)
  omega

/-- **Real 3-Variable Schanuel Implies `Irrational (2^{2^{√2}})` (`restatement (conditional)`).** -/
theorem realSchanuel3_implies_irrational_two_tower_sqrt2 (hS3 : RealSchanuelProp 3) :
    Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) :=
  (realSchanuelAt3_implies_transcendental_two_tower_sqrt2 (hS3 twoTowerSqrt2Exponents)).irrational

/-- **Real 3-Variable Schanuel Implies `T_R5_4c` (`restatement (conditional)`).** -/
theorem realSchanuel3_implies_T_R5_4c (hS3 : RealSchanuelProp 3) :
    PiTower.FrozenRound5.T_R5_4c :=
  Or.inr (realSchanuel3_implies_irrational_two_tower_sqrt2 hS3)

/-! ### 5B: `T_R5_4a` (`^4 r ∉ ℤ`) & `T_R5_4b` (`^4(22/7) ∉ ℤ`) — Exact Minimal Rank `n = 3` (Real, Zero `iπ`) -/

/-- The `N`-free real 3-tuple `![log r, (^2 r) · log r, (^3 r) · log r]` for rational base `r > 1`. -/
noncomputable def ratTowerExponents (r : ℚ) : Fin 3 → ℝ :=
  ![Real.log (r : ℝ),
    PiTower.tetration (r : ℝ) 2 * Real.log (r : ℝ),
    PiTower.tetration (r : ℝ) 3 * Real.log (r : ℝ)]

/-- **Unconditional `ℚ`-linear independence** of `ratTowerExponents r` for every non-integer
rational `r > 1` (uses `t1_1a` and Gelfond–Schneider `t1_1b`, zero assumption on `^4 r`). -/
theorem linIndep_ratTowerExponents (r : ℚ) (hr : 1 < r)
    (hnonint : ¬ ∃ m : ℤ, r = (m : ℚ)) :
    LinearIndependent ℚ (ratTowerExponents r) := by
  have hr_pos : (0 : ℚ) < r := lt_trans zero_lt_one hr
  have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlogr_ne : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hr1_R).ne'
  have htet2_alg : IsAlgebraic ℚ (PiTower.tetration (r : ℝ) 2) := by
    rw [PiTower.tetration_two]
    exact PiTower.GelfondSchneiderCorollaries.isAlgebraic_rat_rpow_self hr_pos
  have htet2_irr : Irrational (PiTower.tetration (r : ℝ) 2) := by
    rw [PiTower.tetration_two]
    exact PiTower.GelfondSchneiderCorollaries.t1_1a r hr_pos hnonint
  have htet3_tr : Transcendental ℚ (PiTower.tetration (r : ℝ) 3) := by
    rw [PiTower.tetration_three]
    exact PiTower.GelfondSchneiderCorollaries.t1_1b r hr_pos hnonint
  have hbase : LinearIndependent ℚ ![(1 : ℝ), PiTower.tetration (r : ℝ) 2, PiTower.tetration (r : ℝ) 3] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) + (g 1 : ℝ) * PiTower.tetration (r : ℝ) 2 +
        (g 2 : ℝ) * PiTower.tetration (r : ℝ) 3 = 0 := by
      simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
    have hg2 : g 2 = 0 := by
      by_contra h2
      have h2R : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h2
      apply htet3_tr
      have heq : PiTower.tetration (r : ℝ) 3 =
          -((g 0 : ℝ) + (g 1 : ℝ) * PiTower.tetration (r : ℝ) 2) * (g 2 : ℝ)⁻¹ := by
        field_simp [h2R]; linarith
      rw [heq]
      have ha0 : IsAlgebraic ℚ (g 0 : ℝ) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (g 0))
      have ha1 : IsAlgebraic ℚ (g 1 : ℝ) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (g 1))
      have ha2 : IsAlgebraic ℚ (g 2 : ℝ) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (g 2))
      exact ((ha0.add (ha1.mul htet2_alg)).neg).mul ha2.inv
    have hsum01 : (g 0 : ℝ) + (g 1 : ℝ) * PiTower.tetration (r : ℝ) 2 = 0 := by
      rw [hg2, Rat.cast_zero, zero_mul, add_zero] at hsum; exact hsum
    have hg1 : g 1 = 0 := by
      by_contra h1
      have h1R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
      apply htet2_irr
      refine ⟨-(g 0 / g 1), ?_⟩
      push_cast; field_simp [h1R]; linarith
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hsum01
      exact Rat.cast_eq_zero.mp hsum01
    intro i; fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  have hmul := PiTower.CoupledComplexTowerRank4.linearIndependent_mul_right_real hbase hlogr_ne
  convert hmul using 1
  ext i; fin_cases i <;> simp [ratTowerExponents]

/-- Unconditional upper bound: for any rational `r > 1`, if `tetration (r : ℝ) 4` is algebraic
over `ℚ`, then the 6-element real Schanuel field of `ratTowerExponents r` has `trdeg_ℚ ≤ 2`. -/
theorem trdeg_ratTower_le_two_of_alg (r : ℚ) (hr : 1 < r)
    (halg : IsAlgebraic ℚ (PiTower.tetration (r : ℝ) 4)) :
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range (ratTowerExponents r) ∪ Set.range (Real.exp ∘ ratTowerExponents r))) ≤
      ((2 : ℕ) : Cardinal) := by
  have hr_pos : (0 : ℚ) < r := lt_trans zero_lt_one hr
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr_pos
  let y : Fin 2 → ℝ := ![Real.log (r : ℝ), PiTower.tetration (r : ℝ) 3]
  let α : ℝ := PiTower.tetration (r : ℝ) 2
  let β : ℝ := PiTower.tetration (r : ℝ) 4
  let L := IntermediateField.adjoin ℚ (insert α (insert β (Set.range y)))
  have hα_mem : α ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hβ_mem : β ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hlogr_mem : Real.log (r : ℝ) ∈ L :=
    IntermediateField.subset_adjoin ℚ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩))
  have htet3_mem : PiTower.tetration (r : ℝ) 3 ∈ L :=
    IntermediateField.subset_adjoin ℚ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩))
  have hsub : IntermediateField.adjoin ℚ
      (Set.range (ratTowerExponents r) ∪ Set.range (Real.exp ∘ ratTowerExponents r)) ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hlogr_mem
      · exact L.mul_mem hα_mem hlogr_mem
      · exact L.mul_mem htet3_mem hlogr_mem
    · simp only [Function.comp_apply]
      fin_cases i
      · change Real.exp (Real.log (r : ℝ)) ∈ L
        rw [Real.exp_log hr_pos_R]
        exact L.algebraMap_mem r
      · change Real.exp (PiTower.tetration (r : ℝ) 2 * Real.log (r : ℝ)) ∈ L
        rw [← PiTower.tetration_exp_log hr_pos_R 2]
        exact htet3_mem
      · change Real.exp (PiTower.tetration (r : ℝ) 3 * Real.log (r : ℝ)) ∈ L
        rw [← PiTower.tetration_exp_log hr_pos_R 3]
        exact hβ_mem
  have hmono := trdeg_le_of_injective (IntermediateField.inclusion hsub)
    (IntermediateField.inclusion_injective hsub)
  have hα_alg : IsAlgebraic ℚ α := by
    change IsAlgebraic ℚ (PiTower.tetration (r : ℝ) 2)
    rw [PiTower.tetration_two]
    exact PiTower.GelfondSchneiderCorollaries.isAlgebraic_rat_rpow_self hr_pos
  exact hmono.trans
    ((PiTower.RationalTowers.trdeg_adjoin_insert_le_of_isAlgebraic hα_alg _).trans
      ((PiTower.RationalTowers.trdeg_adjoin_insert_le_of_isAlgebraic halg _).trans
        (PiTower.RationalTowers.trdeg_adjoin_range_real_le y)))

/-- **Minimal Pointwise `N`-Free Reduction for `^4 r` (`restatement (conditional)`):**
For every non-integer rational `r > 1`, the single real 3-tuple Schanuel bound
`RealSchanuelAt (ratTowerExponents r)` (`n = 3`, zero `iπ`, independent of `N`) implies
`Transcendental ℚ (tetration (r : ℝ) 4)`. -/
theorem realSchanuelAt3_implies_transcendental_tet4_rat (r : ℚ) (hr : 1 < r)
    (hnonint : ¬ ∃ m : ℤ, r = (m : ℚ))
    (hS3 : RealSchanuelAt (ratTowerExponents r)) :
    Transcendental ℚ (PiTower.tetration (r : ℝ) 4) := by
  intro halg
  have hge3 := hS3 (linIndep_ratTowerExponents r hr hnonint)
  have hle2 := trdeg_ratTower_le_two_of_alg r hr halg
  have h32 : (3 : ℕ) ≤ 2 := by exact_mod_cast (hge3.trans hle2)
  omega

/-- Identification between `PiTower.FrozenRound5.tetration` and `PiTower.tetration`. -/
private theorem frozenRound5_tetration_eq (x : ℝ) :
    ∀ n : ℕ, PiTower.FrozenRound5.tetration x n = PiTower.tetration x n
  | 0 => rfl
  | n + 1 => by
    simp [PiTower.FrozenRound5.tetration, PiTower.tetration, frozenRound5_tetration_eq x n]

/-- **Real 3-Variable Schanuel Implies `T_R5_4a` (`restatement (conditional)`):**
Uniformly across ALL positive rationals `r > 0`, `RealSchanuelProp 3` (zero `iπ`) implies
`PiTower.FrozenRound5.T_R5_4a`. -/
theorem realSchanuel3_implies_T_R5_4a (hS3 : RealSchanuelProp 3) :
    PiTower.FrozenRound5.T_R5_4a := by
  intro r hr hN
  by_contra hnonint
  rcases lt_trichotomy r 1 with hlt | rfl | hgt
  · have hlt_R : (r : ℝ) < 1 := by exact_mod_cast hlt
    have hr_pos_R : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hnotint := (PiTower.RationalTowers.t2_1a_i (r : ℝ) hr_pos_R hlt_R).2.2
    rcases hN with ⟨N, hEq⟩
    apply hnotint
    refine ⟨N, ?_⟩
    rw [PiTower.GelfondSchneiderCorollaries.frozen_tetration_eq, ← frozenRound5_tetration_eq]
    exact hEq
  · exact hnonint ⟨1, by simp⟩
  · rcases hN with ⟨N, hEq⟩
    rw [frozenRound5_tetration_eq] at hEq
    apply realSchanuelAt3_implies_transcendental_tet4_rat r hgt hnonint (hS3 (ratTowerExponents r))
    rw [hEq]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))

/-- **Single Pointwise Real 3-Tuple Implies `T_R5_4b` (`^4(22/7) ∉ ℤ`, `restatement (conditional)`).** -/
theorem realSchanuelAt3_22_div_7_implies_T_R5_4b
    (hS3 : RealSchanuelAt (ratTowerExponents (22 / 7))) :
    PiTower.FrozenRound5.T_R5_4b := by
  have hnonint : ¬ ∃ m : ℤ, ((22 : ℚ) / 7) = (m : ℚ) := by
    rintro ⟨m, hm⟩
    have h1 : (22 : ℤ) = 7 * m := by
      have hq : (22 : ℚ) = (7 : ℚ) * (m : ℚ) := by linarith
      exact_mod_cast hq
    omega
  have htr := realSchanuelAt3_implies_transcendental_tet4_rat (22 / 7) (by norm_num) hnonint hS3
  rintro ⟨N, hN⟩
  rw [frozenRound5_tetration_eq] at hN
  apply htr
  have hcast : (((22 : ℚ) / 7 : ℚ) : ℝ) = (22 : ℝ) / 7 := by norm_num
  rw [hcast, hN]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))

/-- **Real 3-Variable Schanuel Implies `T_R5_4b` (`restatement (conditional)`).** -/
theorem realSchanuel3_implies_T_R5_4b (hS3 : RealSchanuelProp 3) :
    PiTower.FrozenRound5.T_R5_4b :=
  realSchanuelAt3_22_div_7_implies_T_R5_4b (hS3 (ratTowerExponents (22 / 7)))

/-! ### 5C: `π^π` — Exact Minimal Rank `n = 3` (Complex, `iπ` Strictly Required) -/

/-- The complex 3-tuple `![i · π, log π, π · log π]` for `π^π`. -/
noncomputable def piPowPiExponents : Fin 3 → ℂ :=
  ![Complex.I * (Real.pi : ℂ), ((Real.log Real.pi : ℝ) : ℂ), ((Real.pi * Real.log Real.pi : ℝ) : ℂ)]

/-- **Unconditional `ℚ`-linear independence** of `![i · π, log π, π · log π]`. -/
theorem linIndep_piPowPiExponents : LinearIndependent ℚ piPowPiExponents := by
  have hbase : LinearIndependent ℚ ![(1 : ℝ), Real.pi] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) + (g 1 : ℝ) * Real.pi = 0 := by
      simpa [Fin.sum_univ_two, Rat.smul_def] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have h1R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
      apply PiTower.transcendental_pi.irrational
      refine ⟨-(g 0 / g 1), ?_⟩
      push_cast; field_simp [h1R]; linarith
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hsum
      exact Rat.cast_eq_zero.mp hsum
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  have hscaled := PiTower.CoupledComplexTowerRank4.linearIndependent_mul_right_real hbase
    PiTower.log_pi_ne_zero
  have hcons := PiTower.CoupledComplexTowerRank4.linearIndependent_cons_mul_I_of_real hscaled
    Real.pi_ne_zero
  convert hcons using 1
  ext i; fin_cases i
  · simp [piPowPiExponents, mul_comm]
  · simp [piPowPiExponents]
  · change ((Real.pi * Real.log Real.pi : ℝ) : ℂ) =
      ((![(1 : ℝ), Real.pi] (1 : Fin 2) * Real.log Real.pi : ℝ) : ℂ)
    simp

/-- Unconditional upper bound: if `π^π` is algebraic over `ℚ`, then the 6-element complex
Schanuel field of `piPowPiExponents` has `trdeg_ℚ ≤ 2`. -/
theorem trdeg_piPowPi_le_two_of_alg (halg : IsAlgebraic ℚ (Real.pi ^ Real.pi)) :
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range piPowPiExponents ∪ Set.range (Complex.exp ∘ piPowPiExponents))) ≤
      ((2 : ℕ) : Cardinal) := by
  let v : Fin 2 → ℂ := ![(Real.pi : ℂ), ((Real.log Real.pi : ℝ) : ℂ)]
  let β : ℂ := ((Real.pi ^ Real.pi : ℝ) : ℂ)
  let L := IntermediateField.adjoin ℚ (insert Complex.I (insert β (Set.range v)))
  have hI : Complex.I ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hβ : β ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hpi : (Real.pi : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩))
  have hlog : ((Real.log Real.pi : ℝ) : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩))
  have hsub : IntermediateField.adjoin ℚ
      (Set.range piPowPiExponents ∪ Set.range (Complex.exp ∘ piPowPiExponents)) ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact L.mul_mem hI hpi
      · exact hlog
      · change ((Real.pi * Real.log Real.pi : ℝ) : ℂ) ∈ L
        rw [Complex.ofReal_mul]; exact L.mul_mem hpi hlog
    · simp only [Function.comp_apply]
      fin_cases i
      · change Complex.exp (Complex.I * (Real.pi : ℂ)) ∈ L
        rw [mul_comm, Complex.exp_pi_mul_I]; exact L.neg_mem L.one_mem
      · change Complex.exp ((Real.log Real.pi : ℝ) : ℂ) ∈ L
        rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]; exact hpi
      · change Complex.exp ((Real.pi * Real.log Real.pi : ℝ) : ℂ) ∈ L
        rw [← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos Real.pi_pos]; exact hβ
  have hmono := trdeg_le_of_injective (IntermediateField.inclusion hsub)
    (IntermediateField.inclusion_injective hsub)
  have hβ_alg : IsAlgebraic ℚ β := PiTower.GelfondSchneiderCorollaries.isAlgebraic_ofReal halg
  have h1 := PiTower.trdeg_adjoin_insert_I_le (insert β (Set.range v))
  have h2 := PiTower.CoupledComplexTowerRank4.trdeg_adjoin_insert_isAlgebraic_rat_le
    (Set.range v) hβ_alg
  have h3 := PiTower.trdeg_adjoin_range_le v
  exact hmono.trans (h1.trans (h2.trans (by simpa using h3)))

/-- **Minimal Pointwise Reduction for `π^π` (`restatement (conditional)`):**
The single complex 3-tuple Schanuel bound `SchanuelAt piPowPiExponents` implies
`Transcendental ℚ (Real.pi ^ Real.pi)`. -/
theorem schanuelAt3_implies_transcendental_pi_pow_pi
    (hS3 : PiTower.SchanuelAt piPowPiExponents) :
    Transcendental ℚ (Real.pi ^ Real.pi) := by
  intro halg
  have hge3 := hS3 linIndep_piPowPiExponents
  have hle2 := trdeg_piPowPi_le_two_of_alg halg
  have h32 : (3 : ℕ) ≤ 2 := by exact_mod_cast (hge3.trans hle2)
  omega

/-- **Complex 3-Variable Schanuel Simultaneously Resolves `π^π`, `2^{2^{√2}}`, `T_R5_4a`, `T_R5_4b`,
and `T_R5_4c` (`restatement (conditional)`).** -/
theorem complexSchanuel3_implies_pi_pow_pi_and_T_R5_4a_b_c (hS3 : ComplexSchanuelProp 3) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∧
    Transcendental ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) ∧
    PiTower.FrozenRound5.T_R5_4a ∧
    PiTower.FrozenRound5.T_R5_4b ∧
    PiTower.FrozenRound5.T_R5_4c := by
  have hR3 : RealSchanuelProp 3 := realSchanuel_of_complexSchanuel hS3
  have hpi : Transcendental ℚ (Real.pi ^ Real.pi) :=
    schanuelAt3_implies_transcendental_pi_pow_pi (hS3 piPowPiExponents)
  have h2 : Transcendental ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) :=
    realSchanuelAt3_implies_transcendental_two_tower_sqrt2 (hR3 twoTowerSqrt2Exponents)
  exact ⟨hpi, h2, realSchanuel3_implies_T_R5_4a hR3, realSchanuel3_implies_T_R5_4b hR3,
    Or.inl hpi.irrational⟩

/-! ### 5D: `T_R5_4d` (`^4 π ∉ ℤ`) — Exact Minimal Rank `n = 5` (Complex, `iπ` Strictly Required) -/

/-- **Complex 5-Variable Schanuel Implies `Transcendental ℚ (^4 π)` (`restatement (conditional)`):**
Using prime-log rank monotonicity `ComplexSchanuelProp 5 → ComplexSchanuelProp 4` together with
`CoupledComplexTowerRank4.schanuel4_and_schanuelAt5_implies_transcendental_tet4_pi`. -/
theorem complexSchanuel5_implies_transcendental_tet4_pi (hS5 : ComplexSchanuelProp 5) :
    Transcendental ℚ (PiTower.tetration Real.pi 4) := by
  have hS4 : PiTower.CoupledComplexTowerRank4.Schanuel4Prop :=
    complexSchanuel_antitone (by decide : 4 ≤ 5) hS5
  exact PiTower.CoupledComplexTowerRank4.schanuel4_and_schanuelAt5_implies_transcendental_tet4_pi
    hS4 (hS5 (PiTower.CoupledComplexTowerRank4.coupledTowerLogs Real.pi))

/-- **Complex 5-Variable Schanuel Implies `T_R5_4d` (`^4 π ∉ ℤ`, `restatement (conditional)`).** -/
theorem complexSchanuel5_implies_T_R5_4d (hS5 : ComplexSchanuelProp 5) :
    PiTower.FrozenRound5.T_R5_4d := by
  rintro ⟨N, hN⟩
  rw [frozenRound5_tetration_eq] at hN
  apply complexSchanuel5_implies_transcendental_tet4_pi hS5
  rw [hN]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))

end S5_MinimalRankReductions

/-! ## Section 6: Sharp `O3` Witnesses (`n - 1` Generator Ceilings & Hypothesis Necessity) -/

section S6_O3Witnesses

/-- **`O3` Sharpness Witness 1 (Why `iπ` & `n = 3` are strictly required for `π^π`):**
Dropping `iπ` from `piPowPiExponents` leaves the real 2-tuple `![log π, π · log π]`.
Even under `IsAlgebraic ℚ (π^π)`, its 4-element Schanuel field is contained in `ℚ(π^π, π, log π)`,
whose transcendence-degree ceiling is `2 = n` (no contradiction with `2 ≤ trdeg`); in fact,
assuming `RealSchanuelAt ![log π, π · log π]` AND `IsAlgebraic ℚ (π^π)` yields exact equality
`trdeg = 2` (equivalent to `AlgebraicIndependent ℚ ![π, log π]`), NOT a contradiction. -/
theorem o3_real_pi_pow_pi_two_tuple_no_contradiction :
    let z : Fin 2 → ℝ := ![Real.log Real.pi, Real.pi * Real.log Real.pi]
    LinearIndependent ℚ z ∧
    (IsAlgebraic ℚ (Real.pi ^ Real.pi) →
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Real.exp ∘ z))) ≤
        ((2 : ℕ) : Cardinal)) ∧
    (IsAlgebraic ℚ (Real.pi ^ Real.pi) → RealSchanuelAt z →
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Real.exp ∘ z))) =
        ((2 : ℕ) : Cardinal)) := by
  intro z
  have hz_li : LinearIndependent ℚ z := by
    have hbase : LinearIndependent ℚ ![(1 : ℝ), Real.pi] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : (g 0 : ℝ) + (g 1 : ℝ) * Real.pi = 0 := by
        simpa [Fin.sum_univ_two, Rat.smul_def] using hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        have h1R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
        apply PiTower.transcendental_pi.irrational; refine ⟨-(g 0 / g 1), ?_⟩
        push_cast; field_simp [h1R]; linarith
      have hg0 : g 0 = 0 := by
        rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hsum; exact Rat.cast_eq_zero.mp hsum
      intro i; fin_cases i
      · exact hg0
      · exact hg1
    have hmul := PiTower.CoupledComplexTowerRank4.linearIndependent_mul_right_real hbase
      PiTower.log_pi_ne_zero
    convert hmul using 1
    ext i; fin_cases i <;> simp [z]
  have hle2 : IsAlgebraic ℚ (Real.pi ^ Real.pi) →
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Real.exp ∘ z))) ≤
        ((2 : ℕ) : Cardinal) := by
    intro halg
    let v : Fin 2 → ℝ := ![Real.pi, Real.log Real.pi]
    let L := IntermediateField.adjoin ℚ (insert (Real.pi ^ Real.pi) (Set.range v))
    have hβ : Real.pi ^ Real.pi ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
    have hpi : Real.pi ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
    have hlog : Real.log Real.pi ∈ L :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
    have hsub : IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Real.exp ∘ z)) ≤ L := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i
        · exact hlog
        · exact L.mul_mem hpi hlog
      · simp only [Function.comp_apply]
        fin_cases i
        · change Real.exp (Real.log Real.pi) ∈ L
          rw [Real.exp_log Real.pi_pos]; exact hpi
        · change Real.exp (Real.pi * Real.log Real.pi) ∈ L
          rw [mul_comm, ← Real.rpow_def_of_pos Real.pi_pos]; exact hβ
    have hmono := trdeg_le_of_injective (IntermediateField.inclusion hsub)
      (IntermediateField.inclusion_injective hsub)
    exact hmono.trans
      ((PiTower.RationalTowers.trdeg_adjoin_insert_le_of_isAlgebraic halg _).trans
        (PiTower.RationalTowers.trdeg_adjoin_range_real_le v))
  refine ⟨hz_li, hle2, fun halg hS2 => le_antisymm (hle2 halg) (hS2 hz_li)⟩

/-- **`O3` Sharpness Witness 2 (`n - 1 = 2` Ceiling for `2^{2^{√2}}`):**
For EVERY injective 2-element subtuple `twoTowerSqrt2Exponents ∘ ι` (`ι : Fin 2 → Fin 3`),
assuming `IsAlgebraic ℚ (2^{2^{√2}})` gives `trdeg ≤ 2 = n`, so 2-variable Schanuel yields exact
equality `trdeg = 2` rather than a contradiction. -/
theorem o3_two_tower_subtuple_two_no_contradiction (ι : Fin 2 → Fin 3) (hι : Function.Injective ι) :
    let z : Fin 2 → ℝ := twoTowerSqrt2Exponents ∘ ι
    LinearIndependent ℚ z ∧
    (IsAlgebraic ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) →
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Real.exp ∘ z))) ≤
        ((2 : ℕ) : Cardinal)) ∧
    (IsAlgebraic ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) → RealSchanuelAt z →
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Real.exp ∘ z))) =
        ((2 : ℕ) : Cardinal)) := by
  intro z
  have hz_li : LinearIndependent ℚ z := linIndep_twoTowerSqrt2Exponents.comp ι hι
  have hle2 : IsAlgebraic ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) →
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Real.exp ∘ z))) ≤
        ((2 : ℕ) : Cardinal) := by
    intro halg
    have hsub : Set.range z ∪ Set.range (Real.exp ∘ z) ⊆
        Set.range twoTowerSqrt2Exponents ∪ Set.range (Real.exp ∘ twoTowerSqrt2Exponents) := by
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Or.inl ⟨ι i, rfl⟩
      · exact Or.inr ⟨ι i, rfl⟩
    exact (trdeg_adjoin_mono ℚ hsub).trans (trdeg_twoTowerSqrt2_le_two_of_alg halg)
  exact ⟨hz_li, hle2, fun halg hS2 => le_antisymm (hle2 halg) (hS2 hz_li)⟩

/-- **`O3` Sharpness Witness 3 (Why `iπ` & `n = 5` are strictly required for `^4 π`):**
Dropping `iπ` from `coupledTowerLogs Real.pi` leaves the real 4-tuple
`![log π, π log π, (^2 π) log π, (^3 π) log π]`. Even under `IsAlgebraic ℚ (^4 π)`, its 8-element
Schanuel field lies inside `ℚ(^4 π, log π, π, ^2 π, ^3 π)` of `trdeg ≤ 4 = n` (consistent with
4-variable Schanuel, and indeed realized in our cyclic-kernel Lock-1 model
`lock1_strongFourExp_insufficient_for_tet4_pi_cyclic_kernel`!). -/
theorem o3_real_pi_tet4_four_tuple_ceiling :
    let z : Fin 4 → ℝ :=
      ![Real.log Real.pi, Real.pi * Real.log Real.pi,
        PiTower.tetration Real.pi 2 * Real.log Real.pi,
        PiTower.tetration Real.pi 3 * Real.log Real.pi]
    IsAlgebraic ℚ (PiTower.tetration Real.pi 4) →
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Real.exp ∘ z))) ≤
        ((4 : ℕ) : Cardinal) := by
  intro z halg4
  let v : Fin 4 → ℝ :=
    ![Real.log Real.pi, Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3]
  let L := IntermediateField.adjoin ℚ (insert (PiTower.tetration Real.pi 4) (Set.range v))
  have htet4 : PiTower.tetration Real.pi 4 ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hlog : Real.log Real.pi ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  have hpi : Real.pi ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
  have htet2 : PiTower.tetration Real.pi 2 ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨2, rfl⟩)
  have htet3 : PiTower.tetration Real.pi 3 ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨3, rfl⟩)
  have hsub : IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Real.exp ∘ z)) ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hlog
      · exact L.mul_mem hpi hlog
      · exact L.mul_mem htet2 hlog
      · exact L.mul_mem htet3 hlog
    · simp only [Function.comp_apply]
      fin_cases i
      · change Real.exp (Real.log Real.pi) ∈ L
        rw [Real.exp_log Real.pi_pos]; exact hpi
      · change Real.exp (Real.pi * Real.log Real.pi) ∈ L
        rw [mul_comm, ← Real.rpow_def_of_pos Real.pi_pos, ← PiTower.tetration_two]; exact htet2
      · change Real.exp (PiTower.tetration Real.pi 2 * Real.log Real.pi) ∈ L
        rw [← PiTower.tetration_exp_log Real.pi_pos 2]; exact htet3
      · change Real.exp (PiTower.tetration Real.pi 3 * Real.log Real.pi) ∈ L
        rw [← PiTower.tetration_exp_log Real.pi_pos 3]; exact htet4
  have hmono := trdeg_le_of_injective (IntermediateField.inclusion hsub)
    (IntermediateField.inclusion_injective hsub)
  exact hmono.trans
    ((PiTower.RationalTowers.trdeg_adjoin_insert_le_of_isAlgebraic halg4 _).trans
      (PiTower.RationalTowers.trdeg_adjoin_range_real_le v))

/-- **`O3` Hypothesis-Necessity Witness 4 (Non-integrality of `r` is required in `linIndep_ratTowerExponents`):**
At the integer base `r = 2`, `ratTowerExponents 2` is `ℚ`-linearly dependent (in fact `^2 2 = 4`,
so `4 * z 0 - z 1 = 0`). -/
theorem o3_rat_tower_int_base_fails :
    ¬ LinearIndependent ℚ (ratTowerExponents 2) ∧
    PiTower.tetration (2 : ℝ) 4 = 65536 := by
  have h22 : PiTower.tetration (2 : ℝ) 2 = 4 := by
    rw [PiTower.tetration_two, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h23 : PiTower.tetration (2 : ℝ) 3 = 16 := by
    rw [PiTower.tetration_succ, h22, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h24 : PiTower.tetration (2 : ℝ) 4 = 65536 := by
    rw [PiTower.tetration_succ, h23, show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  refine ⟨?_, h24⟩
  intro hli
  have h0 := (Fintype.linearIndependent_iff.mp hli) ![(4 : ℚ), -1, 0] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Rat.smul_def, ratTowerExponents, Rat.cast_ofNat,
      Rat.cast_neg, Rat.cast_one, Rat.cast_zero, zero_mul, add_zero, h22]
    ring) 1
  norm_num at h0

/-- **`O3` Hypothesis-Necessity Witness 5 (`ℚ̄`-linear independence cannot be weakened to `ℚ`-linear
independence in `StrongFourExponentialsProp`):**
At `x = y = ![1, √2]`, both pairs are `ℚ`-linearly independent, yet setting `β i j = x i * y j`
(all algebraic!) makes `exp(x i * y j - β i j) = exp 0 = 1` algebraic at all four entries! -/
theorem o3_strongFourExp_qbar_indep_needed :
    let x : Fin 2 → ℂ := ![(1 : ℂ), ((Real.sqrt 2 : ℝ) : ℂ)]
    LinearIndependent ℚ x ∧
    (∀ i j : Fin 2, IsAlgebraic ℚ (x i * x j)) ∧
    (∀ i j : Fin 2, IsAlgebraic ℚ (Complex.exp (x i * x j - x i * x j))) := by
  intro x
  have hx : LinearIndependent ℚ x := linIndep_one_irrational_C irrational_sqrt_two
  have hsqrt : IsAlgebraic ℚ ((Real.sqrt 2 : ℝ) : ℂ) :=
    IsAlgebraic.of_pow (n := 2) two_pos (by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)))
  refine ⟨hx, fun i j => ?_, fun i j => by rw [sub_self, Complex.exp_zero]; exact isAlgebraic_one⟩
  fin_cases i <;> fin_cases j
  · simp [x, isAlgebraic_one]
  · simpa [x] using hsqrt
  · simpa [x] using hsqrt
  · simpa [x] using hsqrt.mul hsqrt

/-- **`O3` Hypothesis-Necessity Witness 6 (`LinearIndependent ℚ` is required in `RealSchanuelProp 3`):**
At `z = ![0, 1, 2]`, the generated field lies inside `ℚ(e)` of `trdeg ≤ 1 < 3`. -/
theorem o3_realSchanuel3_linIndep_needed :
    ∃ z : Fin 3 → ℝ,
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Real.exp ∘ z))) <
        ((3 : ℕ) : Cardinal) := by
  let z : Fin 3 → ℝ := ![0, 1, 2]
  refine ⟨z, ?_⟩
  let gen1 : Fin 1 → ℝ := ![Real.exp 1]
  let L := IntermediateField.adjoin ℚ (Set.range gen1)
  have he1 : Real.exp 1 ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hsub : IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Real.exp ∘ z)) ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact L.zero_mem
      · exact L.one_mem
      · exact L.natCast_mem 2
    · simp only [Function.comp_apply]
      fin_cases i
      · change Real.exp 0 ∈ L; rw [Real.exp_zero]; exact L.one_mem
      · exact he1
      · change Real.exp 2 ∈ L
        have h2 : Real.exp (2 : ℝ) = Real.exp 1 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h2]; exact L.pow_mem he1 2
  have hmono := trdeg_le_of_injective (IntermediateField.inclusion hsub)
    (IntermediateField.inclusion_injective hsub)
  have hle1 : Algebra.trdeg ℚ L ≤ ((1 : ℕ) : Cardinal) :=
    PiTower.RationalTowers.trdeg_adjoin_range_real_le gen1
  exact lt_of_le_of_lt (hmono.trans hle1) (by exact_mod_cast (show (1 : ℕ) < 3 by decide))

end S6_O3Witnesses

end PiTower.MoonshotFourExpAndTowerReductions
