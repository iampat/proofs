import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.CoupledComplexTowerRank4
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.HeightUniformBarrierAndNivenExp
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.MoonshotStructuralRankAndUniversalLock4c
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds
import PiTower.Verified.PiTranscendental
import PiTower.Verified.RationalTowers
import PiTower.Verified.RealSuperRootBarrier
import PiTower.Verified.SchanuelImpliesTet4

/-!
# Round 8 Wave 6 (`w6_a1_zilber_rotundity_codimension`): Zilber's Exponential-Variety Codimension / Rotundity Criterion (`dim V < n` vs `dim V = n`)

Track A (`tet4_pi`), Niche `N1_backward_reduction`.

Unites all four Round 8 Diophantine/transcendence targets against exact-dimension positive decoys via
Zilber's exponential-variety codimension / rotundity dichotomy (`dim V < n` vs `dim V = n`):

1. **Algebraic-Geometric Exponential Variety & Rotundity Framework (`Section 1`):**
   - Represents an exponential-polynomial system on `ℂ^n × ℂ^n` (coordinates `z_0..z_{n-1}` and
     `w_0..w_{n-1}` for `(z, exp z)`) via `ExpVariety n`, `zeroLocus`, `zeroLocusOver`, and
     `jacobian F p : Matrix (Fin m) (Fin (2 * n)) ℂ`.
   - Defines `IsOverdeterminedCodimOne (n d : ℕ) : Prop := d + 1 ≤ n` (`d < n`, non-rotund) and
     `IsExactDimensionRotund (n d : ℕ) : Prop := d = n` (`d = n`, exact-dimension rotund).
   - Proves the Jacobian minor rank criterion (`jacobian_rank_eq_of_minor_det_ne_zero`), the exact
     algebraic-elimination transcendence-degree bounds (`trdeg_le_of_isAlgebraic_over_coords`,
     `trdeg_le_of_adjoin_algBase_eq`, and `trdeg_le_two_mul_sub_jacobian_rank`), an `O3` control
     (`o3_transcendental_coeff_violates_jacobian_trdeg_bound`) showing why `ℚ̄`-definability is needed
     for `trdeg_ℚ ℚ(p) ≤ 2n - rank(jacobian)`, and the general **Schanuel–Rotundity Bridge**
     (`schanuel_refutes_nonrotund_generic_solution` and `schanuel_refutes_overdetermined_codim_one`)
     over any characteristic-zero field `(K, E)`.
2. **Exact Codimension-1 Overdetermination (`dim = n - 1 < n`) for All Four Round 8 Targets (`Section 2`):**
   - **Target 1 (`^4 π = N`, `n = 5`, `m = 6`):** `rank(jacobian) = 6`, generated over `ℚ(i)` by `4`
     elements `{z_1, w_1, w_2, w_3}`, `trdeg_ℚ ≤ 4 < 5 = n`.
   - **Target 2 (`π^π = p/q`, `n = 3`, `m = 4`):** `rank(jacobian) = 4`, generated over `ℚ(i)` by `2`
     elements `{z_1, w_1}`, `trdeg_ℚ ≤ 2 < 3 = n`.
   - **Target 3 (`^4 r = 2` for `r = a/b`, `n = 3`, `m = 4`):** `rank(jacobian) = 4`, generated over
     `ℚ̄` by `2` elements `{z_0, w_1}`, `trdeg_ℚ ≤ 2 < 3 = n`.
   - **Target 4 (`2^(2^√2) = p/q`, `n = 3`, `m = 4`):** `rank(jacobian) = 4`, generated over `ℚ(√2)`
     by `2` elements `{z_0, w_1}`, `trdeg_ℚ ≤ 2 < 3 = n`.
3. **Exact-Dimension Rotund Positive Decoys (`dim = n`) (`Section 3` & `Section 4`):**
   - **Decoy A (`superRoot4 N` without `i * π`, `n = 4`, `m = 4`):** `rank(jacobian) = 4`,
     `2n - m = 4 = n`, and exact `trdeg_ℚ = 4 = n` achieved unconditionally in an algebraically
     closed exponential field `(K, E)` and on `ℝ`/`ℂ` under `RealSchanuelProp 4`.
   - **Decoy B (`r_0^{r_0} = 36` without `i * π`, `n = 2`, `m = 2`):** `rank(jacobian) = 2`,
     `2n - m = 2 = n`, unconditional transcendence `Transcendental ℚ r_0` of the unique real root
     `r_0 ∈ (3, 4)`, and exact `trdeg_ℚ = 2 = n` achieved unconditionally in an algebraically closed
     exponential field `(K, E)` and on `ℝ`/`ℂ` under `RealSchanuelProp 2`.
-/

namespace PiTower.Staging.W6A1ZilberRotundity

open scoped Cardinal Polynomial Matrix
open Matrix
open PiTower
open PiTower.BarrierSchanuelDefectAndEulerGs
open PiTower.MoonshotFourExpAndTowerReductions
open PiTower.MoonshotStructuralRankAndUniversalLock4c
open PiTower.HeightUniformBarrierAndNivenExp

/-! ## Section 1: Algebraic-Geometric Exponential Variety & Rotundity Framework (`ExpVariety n`) -/

/-- Index of the `i`-th additive (`z`) coordinate in `Fin (2 * n)`. -/
def zIdx {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨i.1, by omega⟩

/-- Index of the `i`-th multiplicative/exponential (`w`) coordinate in `Fin (2 * n)`. -/
def wIdx {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨n + i.1, by omega⟩

@[simp]
theorem zIdx_inj {n : ℕ} (i j : Fin n) : zIdx i = zIdx j ↔ i = j := by
  simp [zIdx, Fin.ext_iff]

@[simp]
theorem wIdx_inj {n : ℕ} (i j : Fin n) : wIdx i = wIdx j ↔ i = j := by
  simp [wIdx, Fin.ext_iff]

@[simp]
theorem zIdx_ne_wIdx {n : ℕ} (i j : Fin n) : zIdx i ≠ wIdx j := by
  intro h
  have hval := congrArg Fin.val h
  dsimp [zIdx, wIdx] at hval
  omega

@[simp]
theorem wIdx_ne_zIdx {n : ℕ} (i j : Fin n) : wIdx i ≠ zIdx j :=
  (zIdx_ne_wIdx j i).symm

/-- Polynomial variable `z_i` in `MvPolynomial (Fin (2 * n)) R`. -/
noncomputable abbrev zVar {n : ℕ} {R : Type*} [CommSemiring R] (i : Fin n) :
    MvPolynomial (Fin (2 * n)) R :=
  MvPolynomial.X (zIdx i)

/-- Polynomial variable `w_i` in `MvPolynomial (Fin (2 * n)) R`. -/
noncomputable abbrev wVar {n : ℕ} {R : Type*} [CommSemiring R] (i : Fin n) :
    MvPolynomial (Fin (2 * n)) R :=
  MvPolynomial.X (wIdx i)

/-- Pair two `n`-tuples `z, w : Fin n → K` into a single `2n`-tuple `(z_0..z_{n-1}, w_0..w_{n-1})`. -/
def pairPoint {n : ℕ} {K : Type*} (z w : Fin n → K) : Fin (2 * n) → K :=
  fun k => if h : k.1 < n then z ⟨k.1, h⟩ else w ⟨k.1 - n, by omega⟩

@[simp]
theorem pairPoint_zIdx {n : ℕ} {K : Type*} (z w : Fin n → K) (i : Fin n) :
    pairPoint z w (zIdx i) = z i := by
  simp [pairPoint, zIdx, i.2]

@[simp]
theorem pairPoint_wIdx {n : ℕ} {K : Type*} (z w : Fin n → K) (i : Fin n) :
    pairPoint z w (wIdx i) = w i := by
  have hnot : ¬ n + i.1 < n := by omega
  have hsub : n + i.1 - n = i.1 := by omega
  simp [pairPoint, wIdx, hnot, hsub]

/-- Every index `k : Fin (2 * n)` is either `zIdx i` or `wIdx i` for some `i : Fin n`. -/
theorem eq_zIdx_or_wIdx {n : ℕ} (k : Fin (2 * n)) :
    (∃ i : Fin n, k = zIdx i) ∨ (∃ i : Fin n, k = wIdx i) := by
  by_cases hk : k.1 < n
  · exact Or.inl ⟨⟨k.1, hk⟩, Fin.ext rfl⟩
  · refine Or.inr ⟨⟨k.1 - n, by omega⟩, Fin.ext ?_⟩
    dsimp [wIdx]
    omega

/-- The set of coordinates of `pairPoint z w` is `Set.range z ∪ Set.range w`. -/
theorem range_pairPoint {n : ℕ} {K : Type*} (z w : Fin n → K) :
    Set.range (pairPoint z w) = Set.range z ∪ Set.range w := by
  ext x
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨k, rfl⟩
    rcases eq_zIdx_or_wIdx k with (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨i, by simp⟩
    · exact Or.inr ⟨i, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨zIdx i, by simp⟩
    · exact ⟨wIdx i, by simp⟩

/-- Exponential-graph point `(z, E ∘ z)` in `K^(2n)` for any map `E : K → K`. -/
def expGraphPoint {n : ℕ} {K : Type*} (E : K → K) (z : Fin n → K) : Fin (2 * n) → K :=
  pairPoint z (E ∘ z)

/-- Complex exponential-graph point `(z, Complex.exp ∘ z)` in `ℂ^(2n)`. -/
noncomputable def expGraphPointC {n : ℕ} (z : Fin n → ℂ) : Fin (2 * n) → ℂ :=
  pairPoint z (Complex.exp ∘ z)

@[simp]
theorem expGraphPointC_zIdx {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    expGraphPointC z (zIdx i) = z i :=
  pairPoint_zIdx z (Complex.exp ∘ z) i

@[simp]
theorem expGraphPointC_wIdx {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    expGraphPointC z (wIdx i) = Complex.exp (z i) :=
  pairPoint_wIdx z (Complex.exp ∘ z) i

theorem range_expGraphPointC {n : ℕ} (z : Fin n → ℂ) :
    Set.range (expGraphPointC z) = Set.range z ∪ Set.range (Complex.exp ∘ z) :=
  range_pairPoint z (Complex.exp ∘ z)

/-- An algebraic variety `V` on `ℂ^n × ℂ^n` presented by `numEqns` defining polynomials in
`(z_0..z_{n-1}, w_0..w_{n-1})`. -/
structure ExpVariety (n : ℕ) where
  numEqns : ℕ
  eqns : Fin numEqns → MvPolynomial (Fin (2 * n)) ℂ

/-- Algebraic vanishing locus in `ℂ^(2n)` of a family `F : Fin m → MvPolynomial (Fin (2 * n)) ℂ`. -/
def zeroLocus {n m : ℕ} (F : Fin m → MvPolynomial (Fin (2 * n)) ℂ) : Set (Fin (2 * n) → ℂ) :=
  {p | ∀ j : Fin m, MvPolynomial.eval p (F j) = 0}

/-- Polymorphic vanishing locus in `K^(2n)` of an `R`-polynomial system `F` inside any `R`-algebra `K`. -/
def zeroLocusOver {R K : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin (2 * n)) R) : Set (Fin (2 * n) → K) :=
  {p | ∀ j : Fin m, MvPolynomial.aeval p (F j) = 0}

/-- Jacobian matrix `J_{j, k}(p) = (∂F_j / ∂X_k)(p)` of `F` at `p ∈ ℂ^(2n)`. -/
noncomputable def jacobian {n m : ℕ} (F : Fin m → MvPolynomial (Fin (2 * n)) ℂ)
    (p : Fin (2 * n) → ℂ) : Matrix (Fin m) (Fin (2 * n)) ℂ :=
  Matrix.of fun j k => MvPolynomial.eval p (MvPolynomial.pderiv k (F j))

/-- Algebraic vanishing locus of `V : ExpVariety n`. -/
def ExpVariety.zeroLocus {n : ℕ} (V : ExpVariety n) : Set (Fin (2 * n) → ℂ) :=
  W6A1ZilberRotundity.zeroLocus V.eqns

/-- Jacobian matrix of `V : ExpVariety n` at `p`. -/
noncomputable def ExpVariety.jacobian {n : ℕ} (V : ExpVariety n) (p : Fin (2 * n) → ℂ) :
    Matrix (Fin V.numEqns) (Fin (2 * n)) ℂ :=
  W6A1ZilberRotundity.jacobian V.eqns p

/-- Expected dimension `2 * n - m` of `V : ExpVariety n`. -/
def ExpVariety.expectedDim {n : ℕ} (V : ExpVariety n) : ℕ :=
  2 * n - V.numEqns

/-- Local Jacobian codimension bound `2 * n - rank(jacobian V p)` at `p`. -/
noncomputable def ExpVariety.localCodimBound {n : ℕ} (V : ExpVariety n) (p : Fin (2 * n) → ℂ) : ℕ :=
  2 * n - (V.jacobian p).rank

/-- **Overdetermined Codimension-One Criterion (`d < n`, Non-Rotund):**
The variety dimension bound `d` satisfies `d + 1 ≤ n`, violating Zilber rotundity on a generic
(i.e. `ℚ`-linearly independent) `n`-tuple. -/
def IsOverdeterminedCodimOne (n : ℕ) (d : ℕ) : Prop :=
  d + 1 ≤ n

/-- **Exact-Dimension Rotundity Criterion (`d = n`):**
The variety dimension `d` matches the tuple size `n`, allowing generic intersections with the
exponential graph in `ℂ` and Zilber's pseudo-exponential field `𝔹`. -/
def IsExactDimensionRotund (n : ℕ) (d : ℕ) : Prop :=
  d = n

theorem isOverdeterminedCodimOne_iff_lt (n d : ℕ) :
    IsOverdeterminedCodimOne n d ↔ d < n :=
  Iff.rfl

theorem not_isExactDimensionRotund_of_overdetermined {n d : ℕ}
    (h : IsOverdeterminedCodimOne n d) : ¬ IsExactDimensionRotund n d := by
  unfold IsOverdeterminedCodimOne IsExactDimensionRotund at *
  omega

/-- Power rule for `MvPolynomial.pderiv` over `ℂ` for all `b : ℕ`. -/
theorem pderiv_pow {σ : Type*} [DecidableEq σ] (k : σ) (u : MvPolynomial σ ℂ) :
    ∀ b : ℕ, MvPolynomial.pderiv k (u ^ b) =
      (b : MvPolynomial σ ℂ) * u ^ (b - 1) * MvPolynomial.pderiv k u
  | 0 => by simp
  | 1 => by simp
  | b + 2 => by
    rw [pow_succ u (b + 1), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      pderiv_pow k u (b + 1)]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

/-- Any `m × l` matrix over a field has rank at most `m`. -/
theorem matrix_rank_le_rows {F : Type*} [Field F] {m l : ℕ} (A : Matrix (Fin m) (Fin l) F) :
    A.rank ≤ m := by
  classical
  rw [Matrix.rank_eq_finrank_span_row]
  exact (finrank_span_le_card (Set.range A.row)).trans
    (by simpa using Finset.card_image_le (f := A.row) (s := Finset.univ))

/-- **Jacobian Minor Full-Rank Criterion:**
If an `m × m` column minor `(jacobian F p).submatrix id col` has nonzero determinant, then the `m`
rows of `jacobian F p` are `ℂ`-linearly independent and `(jacobian F p).rank = m`. -/
theorem jacobian_rank_eq_of_minor_det_ne_zero {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin (2 * n)) ℂ) (p : Fin (2 * n) → ℂ)
    (col : Fin m → Fin (2 * n))
    (hdet : ((jacobian F p).submatrix id col).det ≠ 0) :
    LinearIndependent ℂ (jacobian F p).row ∧ (jacobian F p).rank = m := by
  let M : Matrix (Fin m) (Fin m) ℂ := (jacobian F p).submatrix id col
  have hge : m ≤ (jacobian F p).rank :=
    le_rank_of_minor_det_ne_zero (jacobian F p) id col hdet
  have hle : (jacobian F p).rank ≤ m := matrix_rank_le_rows (jacobian F p)
  have hrank : (jacobian F p).rank = m := le_antisymm hle hge
  have hli : LinearIndependent ℂ (jacobian F p).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvec : c ᵥ* M = 0 := by
      ext j
      have hcj := congrFun hc (col j)
      simpa [M, Matrix.vecMul, dotProduct, Matrix.row_apply] using hcj
    have hunit : IsUnit M.det := Ne.isUnit hdet
    have hinv := congrArg (fun v => v ᵥ* M⁻¹) hvec
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M hunit, Matrix.vecMul_one,
      Matrix.zero_vecMul] at hinv
    intro i
    exact congrFun hinv i
  exact ⟨hli, hrank⟩

/-- **Algebraic-Elimination Transcendence-Degree Bound:**
In any characteristic-zero field `K`, if every coordinate of `p : Fin N → K` is algebraic over the
subfield generated over `ℚ` by `d` elements `free : Fin d → K`, then
`Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range p)) ≤ d`. -/
theorem trdeg_le_of_isAlgebraic_over_coords {K : Type} [Field K] [CharZero K] {N d : ℕ}
    (p : Fin N → K) (free : Fin d → K)
    (halg : ∀ k : Fin N,
      IsAlgebraic ↥(IntermediateField.adjoin ℚ (Set.range free)) (p k)) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range p)) ≤ (d : Cardinal) := by
  have h1 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range p)) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range free)) := by
    refine trdeg_adjoin_le_of_forall_isAlgebraic
      (IntermediateField.adjoin ℚ (Set.range free)) ?_
    rintro x ⟨k, rfl⟩
    exact halg k
  have h2 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range free)) ≤ (d : Cardinal) :=
    (PiTower.ExponentialFieldBarrier.trdeg_adjoin_le_card (K := ℚ) (E := K)
      (Set.range free)).trans (by simpa using Cardinal.mk_range_le (f := free))
  exact h1.trans h2

/-- Exact transcendence degree `(n : Cardinal)` for an algebraically independent `n`-tuple `g`. -/
theorem trdeg_adjoin_eq_of_algIndep {K : Type} [Field K] [CharZero K] {n : ℕ} (g : Fin n → K)
    (hind : AlgebraicIndependent ℚ g) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range g)) = (n : Cardinal) := by
  let G := IntermediateField.adjoin ℚ (Set.range g)
  let gG : Fin n → ↥G := fun i => ⟨g i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hgG_ind : AlgebraicIndependent ℚ gG := by
    rw [algebraicIndependent_iff] at hind ⊢
    intro P hP
    apply hind P
    have hcomp : G.val.comp (MvPolynomial.aeval gG) = MvPolynomial.aeval g :=
      MvPolynomial.algHom_ext fun i => by simp [gG]
    have h1 := congrArg (fun φ => φ P) hcomp
    change G.val (MvPolynomial.aeval gG P) = MvPolynomial.aeval g P at h1
    rw [← h1, hP, map_zero]
  have hge : (n : Cardinal) ≤ Algebra.trdeg ℚ ↥G := by
    simpa using hgG_ind.cardinalMk_le_trdeg
  have hle : Algebra.trdeg ℚ ↥G ≤ (n : Cardinal) :=
    (PiTower.ExponentialFieldBarrier.trdeg_adjoin_le_card (K := ℚ) (E := K)
      (Set.range g)).trans (by simpa using Cardinal.mk_range_le (f := g))
  exact le_antisymm hle hge

/-- If `B` is an algebraic intermediate field over `ℚ` inside `ℂ` and `B(p) = B(free)` for
`free : Fin d → ℂ`, then `Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range p)) ≤ d`. -/
theorem trdeg_le_of_adjoin_algBase_eq {N d : ℕ} (B : IntermediateField ℚ ℂ)
    [Algebra.IsAlgebraic ℚ ↥B] (p : Fin N → ℂ) (free : Fin d → ℂ)
    (heq : IntermediateField.adjoin ↥B (Set.range p) =
      IntermediateField.adjoin ↥B (Set.range free)) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range p)) ≤ (d : Cardinal) := by
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range p)
  let GB : IntermediateField ↥B ℂ := IntermediateField.adjoin ↥B (Set.range free)
  have hL_le : L ≤ GB.restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    change x ∈ IntermediateField.adjoin ↥B (Set.range free)
    rw [← heq]
    exact IntermediateField.subset_adjoin ↥B (Set.range p) hx
  let ι : ↥L →ₐ[ℚ] ↥GB :=
    { toFun := fun x => ⟨x.1, hL_le x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have h1 : Algebra.trdeg ℚ ↥L ≤ Algebra.trdeg ℚ ↥GB :=
    trdeg_le_of_injective ι (fun a b h => Subtype.ext (congrArg (fun z : ↥GB => (z : ℂ)) h))
  have hadd := trdeg_add_eq (A := ↥GB) ℚ ↥B
  have hB0 : Algebra.trdeg ℚ ↥B = 0 := trdeg_eq_zero
  rw [hB0, zero_add] at hadd
  have h2 : Algebra.trdeg ↥B ↥GB ≤ (d : Cardinal) :=
    (PiTower.ExponentialFieldBarrier.trdeg_adjoin_le_card (K := ↥B) (E := ℂ)
      (Set.range free)).trans (by simpa using Cardinal.mk_range_le (f := free))
  exact h1.trans (hadd.symm.le.trans h2)

/-- Combining `trdeg_ℚ ℚ(p) ≤ d` with `(jacobian F p).rank = m` and `d + m = 2 * n` yields
`trdeg_ℚ ℚ(p) ≤ 2 * n - rank(jacobian F p)`. -/
theorem trdeg_le_two_mul_sub_jacobian_rank {n m d : ℕ}
    (F : Fin m → MvPolynomial (Fin (2 * n)) ℂ) (p : Fin (2 * n) → ℂ)
    (hrank : (jacobian F p).rank = m) (hdm : d + m = 2 * n)
    (htr : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range p)) ≤ (d : Cardinal)) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range p)) ≤
      ((2 * n - (jacobian F p).rank : ℕ) : Cardinal) := by
  have hd_eq : 2 * n - (jacobian F p).rank = d := by omega
  rwa [hd_eq]

/-- **O3 Necessity Witness for `ℚ̄`-Definability in `trdeg_ℚ ℚ(p) ≤ 2n - rank(jacobian)`:**
When `F` has transcendental complex coefficients (`z_0 - π = 0`, `w_0 - 1 = 0` at `p = (π, 1)`),
`p ∈ zeroLocus F` and `(jacobian F p).rank = 2 = 2 * 1`, so `2 * n - rank = 0`, yet
`trdeg_ℚ ℚ(p) ≥ 1 > 0` because `π` is transcendental over `ℚ`. -/
theorem o3_transcendental_coeff_violates_jacobian_trdeg_bound :
    ∃ (F : Fin 2 → MvPolynomial (Fin (2 * 1)) ℂ) (p : Fin (2 * 1) → ℂ),
      p ∈ zeroLocus F ∧
      (jacobian F p).rank = 2 ∧
      ¬ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range p)) ≤
          ((2 * 1 - (jacobian F p).rank : ℕ) : Cardinal) := by
  let F : Fin 2 → MvPolynomial (Fin (2 * 1)) ℂ
    | 0 => zVar (n := 1) 0 - MvPolynomial.C (Real.pi : ℂ)
    | 1 => wVar (n := 1) 0 - MvPolynomial.C 1
  let col : Fin 2 → Fin (2 * 1)
    | 0 => zIdx (n := 1) 0
    | 1 => wIdx (n := 1) 0
  let p : Fin (2 * 1) → ℂ := pairPoint (n := 1) ![(Real.pi : ℂ)] ![1]
  have hsub : (jacobian F p).submatrix id col = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jacobian, F, col, zIdx, wIdx, MvPolynomial.pderiv_X]
  have hrank : (jacobian F p).rank = 2 := by
    refine (jacobian_rank_eq_of_minor_det_ne_zero F p col ?_).2
    rw [hsub, Matrix.det_one]
    exact one_ne_zero
  refine ⟨F, p, ?_, hrank, ?_⟩
  · intro j
    fin_cases j <;> simp [F, p]
  · intro hle
    rw [hrank, Nat.sub_self, Nat.cast_zero] at hle
    let K := IntermediateField.adjoin ℚ (Set.range p)
    have hpi_tr : Transcendental ℚ (Real.pi : ℂ) := by
      rintro ⟨q, hq_ne, hq_ev⟩
      apply PiTower.transcendental_pi
      refine ⟨q, hq_ne, ?_⟩
      have hcast : Polynomial.aeval (Real.pi : ℂ) q = ((Polynomial.aeval Real.pi q : ℝ) : ℂ) := by
        simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
        push_cast; rfl
      exact Complex.ofReal_eq_zero.mp (hcast ▸ hq_ev)
    have hind1 : AlgebraicIndependent ℚ (fun _ : Fin 1 => (Real.pi : ℂ)) :=
      algebraicIndependent_unique_type_iff.mpr hpi_tr
    have hpi_mem : (Real.pi : ℂ) ∈ K :=
      IntermediateField.subset_adjoin ℚ _ ⟨zIdx (n := 1) 0, by simp [p]⟩
    let fK : Fin 1 → ↥K := fun _ => ⟨(Real.pi : ℂ), hpi_mem⟩
    have hfK_ind : AlgebraicIndependent ℚ fK := by
      rw [algebraicIndependent_iff] at hind1 ⊢
      intro P hP
      apply hind1 P
      have hcomp : K.val.comp (MvPolynomial.aeval fK) =
          MvPolynomial.aeval (fun _ : Fin 1 => (Real.pi : ℂ)) :=
        MvPolynomial.algHom_ext fun _ => by simp [fK]
      have h1 := congrArg (fun φ => φ P) hcomp
      change K.val (MvPolynomial.aeval fK P) = _ at h1
      rw [← h1, hP, map_zero]
    have hge1 : ((1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ ↥K := by
      simpa using hfK_ind.cardinalMk_le_trdeg
    exact not_lt_of_ge hle (lt_of_lt_of_le (by norm_num) hge1)

/-- Pointwise Schanuel property on an `n`-tuple `z : Fin n → K` in any characteristic-zero field `K`
equipped with an exponential map `E : K → K`. -/
def ExpFieldSchanuelAt {K : Type*} [Field K] [CharZero K] (E : K → K) {n : ℕ}
    (z : Fin n → K) : Prop :=
  LinearIndependent ℚ z →
    (n : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (E ∘ z)))

/-- On `(ℂ, Complex.exp)`, `ExpFieldSchanuelAt Complex.exp z` is definitionally `PiTower.SchanuelAt z`. -/
theorem expFieldSchanuelAt_complex_iff {n : ℕ} (z : Fin n → ℂ) :
    ExpFieldSchanuelAt Complex.exp z ↔ PiTower.SchanuelAt z :=
  Iff.rfl

/-- On `(ℝ, Real.exp)`, `ExpFieldSchanuelAt Real.exp z` is definitionally `RealSchanuelAt z`. -/
theorem expFieldSchanuelAt_real_iff {n : ℕ} (z : Fin n → ℝ) :
    ExpFieldSchanuelAt Real.exp z ↔ RealSchanuelAt z :=
  Iff.rfl

/-- **General Schanuel–Rotundity Bridge (`schanuel_refutes_nonrotund_generic_solution`):**
In ANY characteristic-zero exponential field `(K, E)`, if an algebraic locus `Locus ⊆ K^(2n)` is
non-rotund (`trdeg_ℚ ℚ(p) < n` for all `p ∈ Locus`), then NO `ℚ`-linearly independent `n`-tuple
`z : Fin n → K` satisfying Schanuel at `z` can have `(z, E ∘ z) ∈ Locus`. -/
theorem schanuel_refutes_nonrotund_generic_solution
    {K : Type*} [Field K] [CharZero K] (E : K → K) {n : ℕ}
    (Locus : Set (Fin (2 * n) → K))
    (h_nonrotund : ∀ p ∈ Locus,
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range p)) < (n : Cardinal)) :
    ¬ ∃ z : Fin n → K,
        ExpFieldSchanuelAt E z ∧
        LinearIndependent ℚ z ∧
        pairPoint z (E ∘ z) ∈ Locus := by
  rintro ⟨z, hS, hli, hmem⟩
  have hge : (n : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (pairPoint z (E ∘ z)))) := by
    rw [range_pairPoint]
    exact hS hli
  have hlt : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (pairPoint z (E ∘ z)))) <
      (n : Cardinal) :=
    h_nonrotund (pairPoint z (E ∘ z)) hmem
  exact not_lt_of_ge hge hlt

/-- `Units`-valued exponential field wrapper (`E : K → Kˣ`) for `schanuel_refutes_nonrotund_generic_solution`. -/
theorem schanuel_refutes_nonrotund_generic_solution_units
    {K : Type*} [Field K] [CharZero K] (E : K → Kˣ) {n : ℕ}
    (Locus : Set (Fin (2 * n) → K))
    (h_nonrotund : ∀ p ∈ Locus,
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range p)) < (n : Cardinal)) :
    ¬ ∃ z : Fin n → K,
        ExpFieldSchanuelAt (fun x => ((E x : Kˣ) : K)) z ∧
        LinearIndependent ℚ z ∧
        pairPoint z (fun i => ((E (z i) : Kˣ) : K)) ∈ Locus :=
  schanuel_refutes_nonrotund_generic_solution (fun x => ((E x : Kˣ) : K)) Locus h_nonrotund

/-- **Codimension-One Overdetermination Corollary:**
If `IsOverdeterminedCodimOne n d` (`d + 1 ≤ n`) and every `p ∈ Locus` has `trdeg_ℚ ℚ(p) ≤ d`,
then any `ℚ`-linearly independent `z : Fin n → K` satisfying `ExpFieldSchanuelAt E z` is excluded
from `Locus`. -/
theorem schanuel_refutes_overdetermined_codim_one
    {K : Type*} [Field K] [CharZero K] (E : K → K) {n d : ℕ}
    (h_over : IsOverdeterminedCodimOne n d)
    (Locus : Set (Fin (2 * n) → K))
    (h_dim : ∀ p ∈ Locus,
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range p)) ≤ (d : Cardinal))
    (z : Fin n → K) (hS : ExpFieldSchanuelAt E z) (hli : LinearIndependent ℚ z) :
    pairPoint z (E ∘ z) ∉ Locus := by
  intro hmem
  have hd_lt_n : (d : Cardinal) < (n : Cardinal) := by
    exact_mod_cast h_over
  refine schanuel_refutes_nonrotund_generic_solution E Locus
    (fun p hp => lt_of_le_of_lt (h_dim p hp) hd_lt_n) ⟨z, hS, hli, hmem⟩

/-! ## Section 2: Exact Codimension-1 Overdetermination (`dim = n - 1 < n`) for All Four Round 8 Targets -/

/-- The Gaussian rational subfield `ℚ(i) ≤ ℂ`. -/
noncomputable def Qi : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)

instance isAlgebraic_Qi : Algebra.IsAlgebraic ℚ ↥Qi := by
  unfold Qi
  refine IntermediateField.isAlgebraic_adjoin ?_
  rintro x rfl
  refine IsAlgebraic.isIntegral ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun p : Polynomial ℚ => p.eval 0) h0
    simp at hc
  · simp

/-- The real quadratic subfield `ℚ(√2) ≤ ℂ`. -/
noncomputable def QSqrt2 : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({(Real.sqrt 2 : ℂ)} : Set ℂ)

instance isAlgebraic_QSqrt2 : Algebra.IsAlgebraic ℚ ↥QSqrt2 := by
  unfold QSqrt2
  refine IntermediateField.isAlgebraic_adjoin ?_
  rintro x rfl
  refine IsAlgebraic.isIntegral ⟨Polynomial.X ^ 2 - 2, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun p : Polynomial ℚ => p.eval 0) h0
    simp at hc
  · simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
    have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      norm_cast
      exact Real.sq_sqrt (by norm_num)
    rw [hsq, sub_self]

/-- Algebraic closure `ℚ̄ = algebraicClosure ℚ ℂ`. -/
noncomputable abbrev QBarC := algebraicClosure ℚ ℂ

/-! ### Subsection 2.1: Target 1 (`^4 π = N`, `n = 5`, `m = 6` Equations) -/

/-- Defining polynomial system `F_tet4 N` (`n = 5`, `m = 6` equations) for `^4 π = N`:
`w_0 + 1 = 0`, `z_0 - i w_1 = 0`, `z_2 - w_1 z_1 = 0`, `z_3 - w_2 z_1 = 0`,
`z_4 - w_3 z_1 = 0`, `w_4 - N = 0`. -/
noncomputable def F_tet4 (N : ℤ) : Fin 6 → MvPolynomial (Fin (2 * 5)) ℂ
  | 0 => wVar (n := 5) 0 + MvPolynomial.C 1
  | 1 => zVar (n := 5) 0 - MvPolynomial.C Complex.I * wVar (n := 5) 1
  | 2 => zVar (n := 5) 2 - wVar (n := 5) 1 * zVar (n := 5) 1
  | 3 => zVar (n := 5) 3 - wVar (n := 5) 2 * zVar (n := 5) 1
  | 4 => zVar (n := 5) 4 - wVar (n := 5) 3 * zVar (n := 5) 1
  | 5 => wVar (n := 5) 4 - MvPolynomial.C (N : ℂ)

/-- Exponential variety `V_tet4 N : ExpVariety 5` for Target 1 (`^4 π = N`). -/
noncomputable def V_tet4 (N : ℤ) : ExpVariety 5 where
  numEqns := 6
  eqns := F_tet4 N

/-- Selected 6 eliminated coordinate columns `[w_0, z_0, z_2, z_3, z_4, w_4]` for `F_tet4`. -/
def tet4ElimCols : Fin 6 → Fin (2 * 5)
  | 0 => wIdx (n := 5) 0
  | 1 => zIdx (n := 5) 0
  | 2 => zIdx (n := 5) 2
  | 3 => zIdx (n := 5) 3
  | 4 => zIdx (n := 5) 4
  | 5 => wIdx (n := 5) 4

/-- The 4 free coordinates `[z_1, w_1, w_2, w_3]` generating `ℚ(i)(p)` on `zeroLocus (F_tet4 N)`. -/
def tet4FreeCoords {K : Type*} (p : Fin (2 * 5) → K) : Fin 4 → K
  | 0 => p (zIdx (n := 5) 1)
  | 1 => p (wIdx (n := 5) 1)
  | 2 => p (wIdx (n := 5) 2)
  | 3 => p (wIdx (n := 5) 3)

/-- Target 1 expected dimension `2 * 5 - 6 = 4 < 5` satisfies `IsOverdeterminedCodimOne 5 4`. -/
theorem V_tet4_overdetermined (N : ℤ) :
    IsOverdeterminedCodimOne 5 (V_tet4 N).expectedDim := by
  dsimp [IsOverdeterminedCodimOne, V_tet4, ExpVariety.expectedDim]
  omega

/-- Every hypothetical solution of `tetration Real.pi 4 = N` at `s = log π`
(`z = piSchanuelExponents 4`) lies in `zeroLocus (F_tet4 N)`. -/
theorem tet4_solution_mem_zeroLocus {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    expGraphPointC (PiTower.piSchanuelExponents 4) ∈ zeroLocus (F_tet4 N) := by
  let z := PiTower.piSchanuelExponents 4
  have hw0 : Complex.exp (z 0) = -1 := PiTower.exp_piSchanuelExponents_zero 4
  have hw1 : Complex.exp (z 1) = (Real.pi : ℂ) := by
    simpa [PiTower.tetration_one] using PiTower.exp_piSchanuelExponents_succ 4 0 (by decide)
  have hw2 : Complex.exp (z 2) = (PiTower.tetration Real.pi 2 : ℂ) :=
    PiTower.exp_piSchanuelExponents_succ 4 1 (by decide)
  have hw3 : Complex.exp (z 3) = (PiTower.tetration Real.pi 3 : ℂ) :=
    PiTower.exp_piSchanuelExponents_succ 4 2 (by decide)
  have hw4 : Complex.exp (z 4) = (N : ℂ) := by
    have h := PiTower.exp_piSchanuelExponents_succ 4 3 (by decide)
    have hidx : (⟨3 + 1, (by decide : 3 + 1 < 4 + 1)⟩ : Fin 5) = 4 := rfl
    rw [hidx, hN] at h
    simpa [z] using h
  intro j
  fin_cases j <;> dsimp only [F_tet4]
  · simp only [map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, expGraphPointC_wIdx]
    change Complex.exp (z 0) + 1 = 0
    rw [hw0]; ring
  · simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      expGraphPointC_zIdx, expGraphPointC_wIdx]
    change z 0 - Complex.I * Complex.exp (z 1) = 0
    rw [hw1]
    simp [z]
  · simp only [map_sub, map_mul, MvPolynomial.eval_X, expGraphPointC_zIdx, expGraphPointC_wIdx]
    change z 2 - Complex.exp (z 1) * z 1 = 0
    rw [hw1]
    simp [z, PiTower.piSchanuelExponents, PiTower.tetration_zero]
  · simp only [map_sub, map_mul, MvPolynomial.eval_X, expGraphPointC_zIdx, expGraphPointC_wIdx]
    change z 3 - Complex.exp (z 2) * z 1 = 0
    rw [hw2]
    simp [z, PiTower.piSchanuelExponents, PiTower.tetration_zero]
  · simp only [map_sub, map_mul, MvPolynomial.eval_X, expGraphPointC_zIdx, expGraphPointC_wIdx]
    change z 4 - Complex.exp (z 3) * z 1 = 0
    rw [hw3]
    simp [z, PiTower.piSchanuelExponents, PiTower.tetration_zero]
  · simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, expGraphPointC_wIdx]
    change Complex.exp (z 4) - (N : ℂ) = 0
    rw [hw4, sub_self]

/-- Explicit `6 × 6` minor of `jacobian (F_tet4 N) p` on `tet4ElimCols` equals the `6 × 6` identity
matrix, hence has determinant `1 ≠ 0` at every point `p` (in particular every nonzero point). -/
theorem jacobian_F_tet4_minor_det (N : ℤ) (p : Fin (2 * 5) → ℂ) :
    ((jacobian (F_tet4 N) p).submatrix id tet4ElimCols).det = 1 ∧
      ((jacobian (F_tet4 N) p).submatrix id tet4ElimCols).det ≠ 0 := by
  have hsub : (jacobian (F_tet4 N) p).submatrix id tet4ElimCols = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jacobian, F_tet4, tet4ElimCols, zIdx, wIdx, Derivation.leibniz, MvPolynomial.pderiv_X]
  rw [hsub, Matrix.det_one]
  exact ⟨rfl, one_ne_zero⟩

/-- **Target 1 Jacobian Full Rank (`rank = 6`):**
At every point `p` (and in particular every nonzero `p ≠ 0`), `jacobian (F_tet4 N) p` has `6`
linearly independent rows and exact rank `6`. -/
theorem jacobian_F_tet4_rank_eq_six (N : ℤ) (p : Fin (2 * 5) → ℂ) :
    LinearIndependent ℂ (jacobian (F_tet4 N) p).row ∧
      (jacobian (F_tet4 N) p).rank = 6 :=
  jacobian_rank_eq_of_minor_det_ne_zero (F_tet4 N) p tet4ElimCols
    (jacobian_F_tet4_minor_det N p).2

/-- **Target 1 `ℚ(i)`-Elimination (`4` Generators):**
For every `p ∈ zeroLocus (F_tet4 N)`, `ℚ(i)(z_0..z_4, w_0..w_4)` is generated over `ℚ(i)` by ONLY
the `4` elements `{z_1, w_1, w_2, w_3}`. -/
theorem adjoin_Qi_zeroLocus_F_tet4_eq {N : ℤ} {p : Fin (2 * 5) → ℂ}
    (hp : p ∈ zeroLocus (F_tet4 N)) :
    IntermediateField.adjoin ↥Qi (Set.range p) =
      IntermediateField.adjoin ↥Qi (Set.range (tet4FreeCoords p)) := by
  let G := IntermediateField.adjoin ↥Qi (Set.range (tet4FreeCoords p))
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    have hI : Complex.I ∈ G :=
      G.algebraMap_mem ⟨Complex.I, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    have hz1 : p (zIdx (n := 5) 1) ∈ G := IntermediateField.subset_adjoin ↥Qi _ ⟨0, rfl⟩
    have hw1 : p (wIdx (n := 5) 1) ∈ G := IntermediateField.subset_adjoin ↥Qi _ ⟨1, rfl⟩
    have hw2 : p (wIdx (n := 5) 2) ∈ G := IntermediateField.subset_adjoin ↥Qi _ ⟨2, rfl⟩
    have hw3 : p (wIdx (n := 5) 3) ∈ G := IntermediateField.subset_adjoin ↥Qi _ ⟨3, rfl⟩
    have h0 : p (wIdx (n := 5) 0) + 1 = 0 := by simpa [F_tet4] using hp 0
    have h1 : p (zIdx (n := 5) 0) = Complex.I * p (wIdx (n := 5) 1) :=
      sub_eq_zero.mp (by simpa [F_tet4] using hp 1)
    have h2 : p (zIdx (n := 5) 2) = p (wIdx (n := 5) 1) * p (zIdx (n := 5) 1) :=
      sub_eq_zero.mp (by simpa [F_tet4] using hp 2)
    have h3 : p (zIdx (n := 5) 3) = p (wIdx (n := 5) 2) * p (zIdx (n := 5) 1) :=
      sub_eq_zero.mp (by simpa [F_tet4] using hp 3)
    have h4 : p (zIdx (n := 5) 4) = p (wIdx (n := 5) 3) * p (zIdx (n := 5) 1) :=
      sub_eq_zero.mp (by simpa [F_tet4] using hp 4)
    have h5 : p (wIdx (n := 5) 4) = (N : ℂ) :=
      sub_eq_zero.mp (by simpa [F_tet4] using hp 5)
    rintro x ⟨k, rfl⟩
    rcases eq_zIdx_or_wIdx k with (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · change p (zIdx (n := 5) 0) ∈ G; rw [h1]; exact G.mul_mem hI hw1
      · exact hz1
      · change p (zIdx (n := 5) 2) ∈ G; rw [h2]; exact G.mul_mem hw1 hz1
      · change p (zIdx (n := 5) 3) ∈ G; rw [h3]; exact G.mul_mem hw2 hz1
      · change p (zIdx (n := 5) 4) ∈ G; rw [h4]; exact G.mul_mem hw3 hz1
    · fin_cases i
      · change p (wIdx (n := 5) 0) ∈ G; rw [eq_neg_of_add_eq_zero_left h0]; exact G.neg_mem G.one_mem
      · exact hw1
      · exact hw2
      · exact hw3
      · change p (wIdx (n := 5) 4) ∈ G; rw [h5]; exact G.intCast_mem N
  · apply IntermediateField.adjoin.mono
    rintro x ⟨i, rfl⟩
    fin_cases i <;> exact ⟨_, rfl⟩

/-- **Target 1 Codimension-1 Bound (`trdeg ≤ 4 = 2*5 - rank < 5 = n`):**
At every `p ∈ zeroLocus (F_tet4 N)`, `trdeg_ℚ ℚ(p) ≤ 4 = 2 * 5 - rank(jacobian) < 5`. -/
theorem trdeg_zeroLocus_F_tet4_le_four {N : ℤ} {p : Fin (2 * 5) → ℂ}
    (hp : p ∈ zeroLocus (F_tet4 N)) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range p)) ≤ ((4 : ℕ) : Cardinal) ∧
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range p)) ≤
        ((2 * 5 - (jacobian (F_tet4 N) p).rank : ℕ) : Cardinal) ∧
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range p)) < ((5 : ℕ) : Cardinal) := by
  have hle4 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range p)) ≤ ((4 : ℕ) : Cardinal) :=
    trdeg_le_of_adjoin_algBase_eq Qi p (tet4FreeCoords p) (adjoin_Qi_zeroLocus_F_tet4_eq hp)
  have hjac := trdeg_le_two_mul_sub_jacobian_rank (F_tet4 N) p
    (jacobian_F_tet4_rank_eq_six N p).2 (by decide : 4 + 6 = 2 * 5) hle4
  exact ⟨hle4, hjac, lt_of_le_of_lt hle4 (by norm_num)⟩

/-- **Target 1 Refuted via `schanuel_refutes_overdetermined_codim_one`:**
Under `LinearIndependent ℚ (piSchanuelExponents 4)` and `SchanuelAt (piSchanuelExponents 4)`,
codimension-1 non-rotundity of `V_tet4 N` refutes `^4 π = N` for all `N : ℤ`. -/
theorem tet4_refuted_by_schanuel_rotundity
    (hli : LinearIndependent ℚ (PiTower.piSchanuelExponents 4))
    (hS : PiTower.SchanuelAt (PiTower.piSchanuelExponents 4)) :
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  exact schanuel_refutes_overdetermined_codim_one Complex.exp
    (by unfold IsOverdeterminedCodimOne; omega)
    (zeroLocus (F_tet4 N))
    (fun p hp => (trdeg_zeroLocus_F_tet4_le_four hp).1)
    (PiTower.piSchanuelExponents 4) hS hli
    (tet4_solution_mem_zeroLocus hN)

/-! ### Subsection 2.2: Target 2 (`π^π = p/q`, `n = 3`, `m = 4` Equations) -/

/-- Defining polynomial system `F_pipi p q` (`n = 3`, `m = 4` equations) for `π^π = p / q`:
`w_0 + 1 = 0`, `z_0 - i w_1 = 0`, `z_2 - w_1 z_1 = 0`, `q w_2 - p = 0`. -/
noncomputable def F_pipi (p : ℤ) (q : ℕ) : Fin 4 → MvPolynomial (Fin (2 * 3)) ℂ
  | 0 => wVar (n := 3) 0 + MvPolynomial.C 1
  | 1 => zVar (n := 3) 0 - MvPolynomial.C Complex.I * wVar (n := 3) 1
  | 2 => zVar (n := 3) 2 - wVar (n := 3) 1 * zVar (n := 3) 1
  | 3 => MvPolynomial.C (q : ℂ) * wVar (n := 3) 2 - MvPolynomial.C (p : ℂ)

/-- Exponential variety `V_pipi p q : ExpVariety 3` for Target 2 (`π^π = p/q`). -/
noncomputable def V_pipi (p : ℤ) (q : ℕ) : ExpVariety 3 where
  numEqns := 4
  eqns := F_pipi p q

/-- Selected 4 eliminated coordinate columns `[w_0, z_0, z_2, w_2]` for `F_pipi`. -/
def pipiElimCols : Fin 4 → Fin (2 * 3)
  | 0 => wIdx (n := 3) 0
  | 1 => zIdx (n := 3) 0
  | 2 => zIdx (n := 3) 2
  | 3 => wIdx (n := 3) 2

/-- The 2 free coordinates `[z_1, w_1]` generating `ℚ(i)(pt)` on `zeroLocus (F_pipi p q)`. -/
def pipiFreeCoords {K : Type*} (pt : Fin (2 * 3) → K) : Fin 2 → K
  | 0 => pt (zIdx (n := 3) 1)
  | 1 => pt (wIdx (n := 3) 1)

/-- Target 2 expected dimension `2 * 3 - 4 = 2 < 3` satisfies `IsOverdeterminedCodimOne 3 2`. -/
theorem V_pipi_overdetermined (p : ℤ) (q : ℕ) :
    IsOverdeterminedCodimOne 3 (V_pipi p q).expectedDim := by
  dsimp [IsOverdeterminedCodimOne, V_pipi, ExpVariety.expectedDim]
  omega

/-- Every hypothetical solution `Real.pi ^ Real.pi = (p : ℝ) / (q : ℝ)` (`q ≠ 0`) lies in
`zeroLocus (F_pipi p q)` at `z = piPowPiExponents`. -/
theorem pipi_solution_mem_zeroLocus {p : ℤ} {q : ℕ} (hq : q ≠ 0)
    (hEq : Real.pi ^ Real.pi = (p : ℝ) / (q : ℝ)) :
    expGraphPointC piPowPiExponents ∈ zeroLocus (F_pipi p q) := by
  have hw0 : Complex.exp (piPowPiExponents 0) = -1 := by
    change Complex.exp (Complex.I * (Real.pi : ℂ)) = -1
    rw [mul_comm, Complex.exp_pi_mul_I]
  have hw1 : Complex.exp (piPowPiExponents 1) = (Real.pi : ℂ) := by
    change Complex.exp ((Real.log Real.pi : ℝ) : ℂ) = (Real.pi : ℂ)
    rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
  have hw2 : Complex.exp (piPowPiExponents 2) = (p : ℂ) / (q : ℂ) := by
    change Complex.exp (((Real.pi * Real.log Real.pi : ℝ) : ℂ)) = (p : ℂ) / (q : ℂ)
    rw [← Complex.ofReal_exp]
    have hexp : Real.exp (Real.pi * Real.log Real.pi) = Real.pi ^ Real.pi := by
      rw [Real.rpow_def_of_pos Real.pi_pos, mul_comm]
    rw [hexp, hEq]
    push_cast; rfl
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  intro j
  fin_cases j <;> dsimp only [F_pipi]
  · simp only [map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, expGraphPointC_wIdx]
    rw [hw0]; ring
  · simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      expGraphPointC_zIdx, expGraphPointC_wIdx]
    rw [hw1]
    simp [piPowPiExponents]
  · simp only [map_sub, map_mul, MvPolynomial.eval_X, expGraphPointC_zIdx, expGraphPointC_wIdx]
    rw [hw1]
    simp [piPowPiExponents]
  · simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, expGraphPointC_wIdx]
    rw [hw2, mul_div_cancel₀ _ hqC, sub_self]

/-- Explicit `4 × 4` minor determinant of `jacobian (F_pipi p q) pt` on `pipiElimCols` equals
`(q : ℂ) ≠ 0` whenever `q ≠ 0`. -/
theorem jacobian_F_pipi_minor_det (p : ℤ) {q : ℕ} (hq : q ≠ 0) (pt : Fin (2 * 3) → ℂ) :
    ((jacobian (F_pipi p q) pt).submatrix id pipiElimCols).det = (q : ℂ) ∧
      ((jacobian (F_pipi p q) pt).submatrix id pipiElimCols).det ≠ 0 := by
  let diagFn : Fin 4 → ℂ
    | 0 => 1
    | 1 => 1
    | 2 => 1
    | 3 => (q : ℂ)
  have hsub : (jacobian (F_pipi p q) pt).submatrix id pipiElimCols =
      Matrix.diagonal diagFn := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jacobian, F_pipi, pipiElimCols, diagFn, zIdx, wIdx, Derivation.leibniz,
        MvPolynomial.pderiv_X]
  rw [hsub, Matrix.det_diagonal]
  have hprod : (∏ i : Fin 4, diagFn i) = (q : ℂ) := by
    rw [Fin.prod_univ_four]
    dsimp [diagFn]
    ring
  rw [hprod]
  exact ⟨rfl, Nat.cast_ne_zero.mpr hq⟩

/-- **Target 2 Jacobian Full Rank (`rank = 4`):**
Whenever `q ≠ 0`, `jacobian (F_pipi p q) pt` has `4` linearly independent rows and exact rank `4`. -/
theorem jacobian_F_pipi_rank_eq_four (p : ℤ) {q : ℕ} (hq : q ≠ 0) (pt : Fin (2 * 3) → ℂ) :
    LinearIndependent ℂ (jacobian (F_pipi p q) pt).row ∧
      (jacobian (F_pipi p q) pt).rank = 4 :=
  jacobian_rank_eq_of_minor_det_ne_zero (F_pipi p q) pt pipiElimCols
    (jacobian_F_pipi_minor_det p hq pt).2

/-- **Target 2 `ℚ(i)`-Elimination (`2` Generators):**
For `q ≠ 0` and `pt ∈ zeroLocus (F_pipi p q)`, `ℚ(i)(z_0..z_2, w_0..w_2)` is generated over `ℚ(i)`
by ONLY the `2` elements `{z_1, w_1}`. -/
theorem adjoin_Qi_zeroLocus_F_pipi_eq {p : ℤ} {q : ℕ} (hq : q ≠ 0) {pt : Fin (2 * 3) → ℂ}
    (hpt : pt ∈ zeroLocus (F_pipi p q)) :
    IntermediateField.adjoin ↥Qi (Set.range pt) =
      IntermediateField.adjoin ↥Qi (Set.range (pipiFreeCoords pt)) := by
  let G := IntermediateField.adjoin ↥Qi (Set.range (pipiFreeCoords pt))
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    have hI : Complex.I ∈ G :=
      G.algebraMap_mem ⟨Complex.I, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    have hz1 : pt (zIdx (n := 3) 1) ∈ G := IntermediateField.subset_adjoin ↥Qi _ ⟨0, rfl⟩
    have hw1 : pt (wIdx (n := 3) 1) ∈ G := IntermediateField.subset_adjoin ↥Qi _ ⟨1, rfl⟩
    have h0 : pt (wIdx (n := 3) 0) + 1 = 0 := by simpa [F_pipi] using hpt 0
    have h1 : pt (zIdx (n := 3) 0) = Complex.I * pt (wIdx (n := 3) 1) :=
      sub_eq_zero.mp (by simpa [F_pipi] using hpt 1)
    have h2 : pt (zIdx (n := 3) 2) = pt (wIdx (n := 3) 1) * pt (zIdx (n := 3) 1) :=
      sub_eq_zero.mp (by simpa [F_pipi] using hpt 2)
    have h3 : (q : ℂ) * pt (wIdx (n := 3) 2) - (p : ℂ) = 0 := by simpa [F_pipi] using hpt 3
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have hw2_eq : pt (wIdx (n := 3) 2) = (p : ℂ) / (q : ℂ) := by
      rw [eq_div_iff hqC, mul_comm]
      exact sub_eq_zero.mp h3
    rintro x ⟨k, rfl⟩
    rcases eq_zIdx_or_wIdx k with (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · change pt (zIdx (n := 3) 0) ∈ G; rw [h1]; exact G.mul_mem hI hw1
      · exact hz1
      · change pt (zIdx (n := 3) 2) ∈ G; rw [h2]; exact G.mul_mem hw1 hz1
    · fin_cases i
      · change pt (wIdx (n := 3) 0) ∈ G; rw [eq_neg_of_add_eq_zero_left h0]; exact G.neg_mem G.one_mem
      · exact hw1
      · change pt (wIdx (n := 3) 2) ∈ G; rw [hw2_eq]; exact G.div_mem (G.intCast_mem p) (G.natCast_mem q)
  · apply IntermediateField.adjoin.mono
    rintro x ⟨i, rfl⟩
    fin_cases i <;> exact ⟨_, rfl⟩

/-- **Target 2 Codimension-1 Bound (`trdeg ≤ 2 = 2*3 - rank < 3 = n`):**
For `q ≠ 0` and `pt ∈ zeroLocus (F_pipi p q)`, `trdeg_ℚ ℚ(pt) ≤ 2 = 2 * 3 - rank(jacobian) < 3`. -/
theorem trdeg_zeroLocus_F_pipi_le_two {p : ℤ} {q : ℕ} (hq : q ≠ 0) {pt : Fin (2 * 3) → ℂ}
    (hpt : pt ∈ zeroLocus (F_pipi p q)) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range pt)) ≤ ((2 : ℕ) : Cardinal) ∧
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range pt)) ≤
        ((2 * 3 - (jacobian (F_pipi p q) pt).rank : ℕ) : Cardinal) ∧
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range pt)) < ((3 : ℕ) : Cardinal) := by
  have hle2 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range pt)) ≤ ((2 : ℕ) : Cardinal) :=
    trdeg_le_of_adjoin_algBase_eq Qi pt (pipiFreeCoords pt) (adjoin_Qi_zeroLocus_F_pipi_eq hq hpt)
  have hjac := trdeg_le_two_mul_sub_jacobian_rank (F_pipi p q) pt
    (jacobian_F_pipi_rank_eq_four p hq pt).2 (by decide : 2 + 4 = 2 * 3) hle2
  exact ⟨hle2, hjac, lt_of_le_of_lt hle2 (by norm_num)⟩

/-- **Target 2 Refuted via `schanuel_refutes_overdetermined_codim_one`:**
Under `SchanuelAt piPowPiExponents` (with zero linear-independence assumption, since
`linIndep_piPowPiExponents` is unconditional), codimension-1 non-rotundity of `V_pipi` implies
`Irrational (Real.pi ^ Real.pi)`. -/
theorem pipi_irrational_of_schanuel_rotundity
    (hS : PiTower.SchanuelAt piPowPiExponents) :
    Irrational (Real.pi ^ Real.pi) := by
  rintro ⟨r, hr⟩
  have hq : r.den ≠ 0 := r.den_ne_zero
  have hEq : Real.pi ^ Real.pi = (r.num : ℝ) / (r.den : ℝ) := by
    rw [← hr, Rat.cast_def]
  exact schanuel_refutes_overdetermined_codim_one Complex.exp
    (by unfold IsOverdeterminedCodimOne; omega)
    (zeroLocus (F_pipi r.num r.den))
    (fun pt hpt => (trdeg_zeroLocus_F_pipi_le_two hq hpt).1)
    piPowPiExponents hS linIndep_piPowPiExponents
    (pipi_solution_mem_zeroLocus hq hEq)

/-! ### Subsection 2.3: Target 3 (`^4 r = 2` for `r = a/b`, `n = 3`, `m = 4` Equations) -/

/-- Defining polynomial system `F_tet4_rat a b` (`n = 3`, `m = 4` equations) for `^4 r = 2`
with `r = a / b`:
`w_0 - r = 0`, `z_1^b - r^a z_0^b = 0`, `z_2 - w_1 z_0 = 0`, `w_2 - 2 = 0`. -/
noncomputable def F_tet4_rat (a b : ℕ) : Fin 4 → MvPolynomial (Fin (2 * 3)) ℂ
  | 0 => wVar (n := 3) 0 - MvPolynomial.C ((a : ℂ) / (b : ℂ))
  | 1 => zVar (n := 3) 1 ^ b - MvPolynomial.C (((a : ℂ) / (b : ℂ)) ^ a) * zVar (n := 3) 0 ^ b
  | 2 => zVar (n := 3) 2 - wVar (n := 3) 1 * zVar (n := 3) 0
  | 3 => wVar (n := 3) 2 - MvPolynomial.C 2

/-- Exponential variety `V_tet4_rat a b : ExpVariety 3` for Target 3 (`^4 r = 2`). -/
noncomputable def V_tet4_rat (a b : ℕ) : ExpVariety 3 where
  numEqns := 4
  eqns := F_tet4_rat a b

/-- Selected 4 eliminated coordinate columns `[w_0, z_1, z_2, w_2]` for `F_tet4_rat`. -/
def tet4RatElimCols : Fin 4 → Fin (2 * 3)
  | 0 => wIdx (n := 3) 0
  | 1 => zIdx (n := 3) 1
  | 2 => zIdx (n := 3) 2
  | 3 => wIdx (n := 3) 2

/-- The 2 free coordinates `[z_0, w_1]` generating `ℚ̄(pt)` on `zeroLocus (F_tet4_rat a b)`. -/
def tet4RatFreeCoords {K : Type*} (pt : Fin (2 * 3) → K) : Fin 2 → K
  | 0 => pt (zIdx (n := 3) 0)
  | 1 => pt (wIdx (n := 3) 1)

/-- Complex lift of `ratTowerExponents r` (`![log r, (^2 r) * log r, (^3 r) * log r]`). -/
noncomputable def ratTowerExponentsC (r : ℚ) : Fin 3 → ℂ :=
  fun i => ((ratTowerExponents r i : ℝ) : ℂ)

/-- Target 3 expected dimension `2 * 3 - 4 = 2 < 3` satisfies `IsOverdeterminedCodimOne 3 2`. -/
theorem V_tet4_rat_overdetermined (a b : ℕ) :
    IsOverdeterminedCodimOne 3 (V_tet4_rat a b).expectedDim := by
  dsimp [IsOverdeterminedCodimOne, V_tet4_rat, ExpVariety.expectedDim]
  omega

/-- Every hypothetical solution `PiTower.tetration (r : ℝ) 4 = 2` (`1 < r`, `a = r.num.toNat`,
`b = r.den`) lies in `zeroLocus (F_tet4_rat a b)` with `z_1 ≠ 0`. -/
theorem tet4_rat_solution_mem_zeroLocus {r : ℚ} (hr : 1 < r)
    (htet4 : PiTower.tetration (r : ℝ) 4 = 2) :
    expGraphPointC (ratTowerExponentsC r) ∈ zeroLocus (F_tet4_rat r.num.toNat r.den) ∧
      expGraphPointC (ratTowerExponentsC r) (zIdx (n := 3) 1) ≠ 0 := by
  let a : ℕ := r.num.toNat
  let b : ℕ := r.den
  have hr_pos_Q : (0 : ℚ) < r := lt_trans zero_lt_one hr
  have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := lt_trans zero_lt_one hr1_R
  have hnum_pos : (0 : ℤ) < r.num := Rat.num_pos.mpr hr_pos_Q
  have ha_cast : (r.num : ℝ) = (a : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hnum_pos.le).symm
  have hr_eq_ab : (r : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def, ha_cast]
  have hb_pos : 0 < b := r.pos
  have hb_ne_R : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  have htet2_pow : (PiTower.tetration (r : ℝ) 2) ^ b = (r : ℝ) ^ a := by
    rw [PiTower.tetration_two, ← Real.rpow_natCast ((r : ℝ) ^ (r : ℝ)) b,
      ← Real.rpow_mul hr_pos_R.le]
    have hmul : (r : ℝ) * (b : ℝ) = (a : ℝ) := by
      rw [hr_eq_ab, div_mul_cancel₀ _ hb_ne_R]
    rw [hmul, Real.rpow_natCast]
  have hw0 : Complex.exp (ratTowerExponentsC r 0) = (a : ℂ) / (b : ℂ) := by
    change Complex.exp ((Real.log (r : ℝ) : ℝ) : ℂ) = (a : ℂ) / (b : ℂ)
    rw [← Complex.ofReal_exp, Real.exp_log hr_pos_R, hr_eq_ab]
    push_cast; rfl
  have hw1 : Complex.exp (ratTowerExponentsC r 1) = (PiTower.tetration (r : ℝ) 3 : ℂ) := by
    change Complex.exp (((PiTower.tetration (r : ℝ) 2 * Real.log (r : ℝ) : ℝ) : ℂ)) = _
    rw [← Complex.ofReal_exp, (PiTower.tetration_exp_log hr_pos_R 2).symm]
  have hw2 : Complex.exp (ratTowerExponentsC r 2) = 2 := by
    change Complex.exp (((PiTower.tetration (r : ℝ) 3 * Real.log (r : ℝ) : ℝ) : ℂ)) = 2
    rw [← Complex.ofReal_exp, (PiTower.tetration_exp_log hr_pos_R 3).symm, htet4]
    norm_num
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j <;> dsimp only [F_tet4_rat]
    · simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, expGraphPointC_wIdx]
      rw [hw0]; ring
    · simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
        expGraphPointC_zIdx]
      have hreal : (PiTower.tetration (r : ℝ) 2 * Real.log (r : ℝ)) ^ b -
          ((a : ℝ) / (b : ℝ)) ^ a * (Real.log (r : ℝ)) ^ b = 0 := by
        rw [mul_pow, htet2_pow, hr_eq_ab, sub_self]
      simpa [ratTowerExponentsC, ratTowerExponents, a, b] using congrArg (fun x : ℝ => (x : ℂ)) hreal
    · simp only [map_sub, map_mul, MvPolynomial.eval_X, expGraphPointC_zIdx, expGraphPointC_wIdx]
      rw [hw1]
      have hz2 : ratTowerExponentsC r 2 =
          ((PiTower.tetration (r : ℝ) 3 * Real.log (r : ℝ) : ℝ) : ℂ) := rfl
      have hz0 : ratTowerExponentsC r 0 = ((Real.log (r : ℝ) : ℝ) : ℂ) := rfl
      rw [hz2, hz0]
      push_cast; ring
    · simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, expGraphPointC_wIdx]
      rw [hw2, sub_self]
  · simp only [expGraphPointC_zIdx, ratTowerExponentsC, ratTowerExponents, Matrix.cons_val_one,
      ne_eq, Complex.ofReal_eq_zero]
    have hlog_pos : 0 < Real.log (r : ℝ) := Real.log_pos hr1_R
    have htet2_pos : 0 < PiTower.tetration (r : ℝ) 2 := by
      rw [PiTower.tetration_two]
      exact Real.rpow_pos_of_pos hr_pos_R _
    exact (mul_pos htet2_pos hlog_pos).ne'

/-- Explicit `4 × 4` minor determinant of `jacobian (F_tet4_rat a b) pt` on `tet4RatElimCols`
equals `(b : ℂ) * pt (zIdx 1) ^ (b - 1)`, which is nonzero whenever `0 < b` and `pt (zIdx 1) ≠ 0`. -/
theorem jacobian_F_tet4_rat_minor_det (a : ℕ) {b : ℕ} (hb : 0 < b) {pt : Fin (2 * 3) → ℂ}
    (hz1 : pt (zIdx (n := 3) 1) ≠ 0) :
    ((jacobian (F_tet4_rat a b) pt).submatrix id tet4RatElimCols).det =
        (b : ℂ) * pt (zIdx (n := 3) 1) ^ (b - 1) ∧
      ((jacobian (F_tet4_rat a b) pt).submatrix id tet4RatElimCols).det ≠ 0 := by
  let diagFn : Fin 4 → ℂ
    | 0 => 1
    | 1 => (b : ℂ) * pt (zIdx (n := 3) 1) ^ (b - 1)
    | 2 => 1
    | 3 => 1
  have hsub : (jacobian (F_tet4_rat a b) pt).submatrix id tet4RatElimCols =
      Matrix.diagonal diagFn := by
    ext i j
    fin_cases i
    · fin_cases j <;> simp [jacobian, F_tet4_rat, tet4RatElimCols, diagFn, zIdx, wIdx,
        MvPolynomial.pderiv_X]
    · fin_cases j <;>
        (dsimp only [jacobian, Matrix.submatrix_apply, Matrix.of_apply, F_tet4_rat, id_eq]
         rw [map_sub, pderiv_pow]
         simp [tet4RatElimCols, diagFn, zIdx, wIdx, Derivation.leibniz, pderiv_pow,
           MvPolynomial.pderiv_X])
    · fin_cases j <;> simp [jacobian, F_tet4_rat, tet4RatElimCols, diagFn, zIdx, wIdx,
        Derivation.leibniz, MvPolynomial.pderiv_X]
    · fin_cases j <;> simp [jacobian, F_tet4_rat, tet4RatElimCols, diagFn, zIdx, wIdx,
        MvPolynomial.pderiv_X]
  rw [hsub, Matrix.det_diagonal]
  have hprod : (∏ i : Fin 4, diagFn i) = (b : ℂ) * pt (zIdx (n := 3) 1) ^ (b - 1) := by
    rw [Fin.prod_univ_four]
    dsimp [diagFn]
    ring
  rw [hprod]
  exact ⟨rfl, mul_ne_zero (Nat.cast_ne_zero.mpr hb.ne') (pow_ne_zero (b - 1) hz1)⟩

/-- **Target 3 Jacobian Full Rank (`rank = 4`):**
Whenever `0 < b` and `pt (zIdx 1) ≠ 0`, `jacobian (F_tet4_rat a b) pt` has `4` linearly independent
rows and exact rank `4`. -/
theorem jacobian_F_tet4_rat_rank_eq_four (a : ℕ) {b : ℕ} (hb : 0 < b) {pt : Fin (2 * 3) → ℂ}
    (hz1 : pt (zIdx (n := 3) 1) ≠ 0) :
    LinearIndependent ℂ (jacobian (F_tet4_rat a b) pt).row ∧
      (jacobian (F_tet4_rat a b) pt).rank = 4 :=
  jacobian_rank_eq_of_minor_det_ne_zero (F_tet4_rat a b) pt tet4RatElimCols
    (jacobian_F_tet4_rat_minor_det a hb hz1).2

/-- **Target 3 `ℚ̄`-Elimination (`2` Generators):**
For `0 < b` and EVERY `pt ∈ zeroLocus (F_tet4_rat a b)`, `ℚ̄(z_0..z_2, w_0..w_2)` is generated
over `ℚ̄` by ONLY the `2` elements `{z_0, w_1}`. -/
theorem adjoin_QBar_zeroLocus_F_tet4_rat_eq (a : ℕ) {b : ℕ} (hb : 0 < b) {pt : Fin (2 * 3) → ℂ}
    (hpt : pt ∈ zeroLocus (F_tet4_rat a b)) :
    IntermediateField.adjoin ↥QBarC (Set.range pt) =
      IntermediateField.adjoin ↥QBarC (Set.range (tet4RatFreeCoords pt)) := by
  let G := IntermediateField.adjoin ↥QBarC (Set.range (tet4RatFreeCoords pt))
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    have hz0 : pt (zIdx (n := 3) 0) ∈ G := IntermediateField.subset_adjoin ↥QBarC _ ⟨0, rfl⟩
    have hw1 : pt (wIdx (n := 3) 1) ∈ G := IntermediateField.subset_adjoin ↥QBarC _ ⟨1, rfl⟩
    have h0' : pt (wIdx (n := 3) 0) = (a : ℂ) / (b : ℂ) :=
      sub_eq_zero.mp (by simpa [F_tet4_rat] using hpt 0)
    have h1' : pt (zIdx (n := 3) 1) ^ b = ((a : ℂ) / (b : ℂ)) ^ a * pt (zIdx (n := 3) 0) ^ b :=
      sub_eq_zero.mp (by simpa [F_tet4_rat] using hpt 1)
    have h2' : pt (zIdx (n := 3) 2) = pt (wIdx (n := 3) 1) * pt (zIdx (n := 3) 0) :=
      sub_eq_zero.mp (by simpa [F_tet4_rat] using hpt 2)
    have h3' : pt (wIdx (n := 3) 2) = 2 :=
      sub_eq_zero.mp (by simpa [F_tet4_rat] using hpt 3)
    have hz1 : pt (zIdx (n := 3) 1) ∈ G := by
      by_cases hz0_zero : pt (zIdx (n := 3) 0) = 0
      · rw [hz0_zero, zero_pow hb.ne', mul_zero] at h1'
        rw [eq_zero_of_pow_eq_zero h1']
        exact G.zero_mem
      · let u : ℂ := pt (zIdx (n := 3) 1) / pt (zIdx (n := 3) 0)
        have hu_pow : u ^ b = ((((a : ℚ) / (b : ℚ)) ^ a : ℚ) : ℂ) := by
          dsimp [u]
          rw [div_pow, h1', mul_div_cancel_right₀ _ (pow_ne_zero b hz0_zero)]
          push_cast; rfl
        have hu_alg : IsAlgebraic ℚ u := by
          refine IsAlgebraic.of_pow hb ?_
          rw [hu_pow]
          exact isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (((a : ℚ) / (b : ℚ)) ^ a)
        have hu_mem : u ∈ G :=
          G.algebraMap_mem ⟨u, mem_algebraicClosure_iff.mpr hu_alg⟩
        have hz1_eq : pt (zIdx (n := 3) 1) = u * pt (zIdx (n := 3) 0) :=
          (div_mul_cancel₀ _ hz0_zero).symm
        rw [hz1_eq]
        exact G.mul_mem hu_mem hz0
    rintro x ⟨k, rfl⟩
    rcases eq_zIdx_or_wIdx k with (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hz0
      · exact hz1
      · change pt (zIdx (n := 3) 2) ∈ G; rw [h2']; exact G.mul_mem hw1 hz0
    · fin_cases i
      · change pt (wIdx (n := 3) 0) ∈ G; rw [h0']; exact G.div_mem (G.natCast_mem a) (G.natCast_mem b)
      · exact hw1
      · change pt (wIdx (n := 3) 2) ∈ G; rw [h3']; simp
  · apply IntermediateField.adjoin.mono
    rintro x ⟨i, rfl⟩
    fin_cases i <;> exact ⟨_, rfl⟩

/-- **Target 3 Codimension-1 Bound (`trdeg ≤ 2 = 2*3 - rank < 3 = n`):**
For `0 < b` and `pt ∈ zeroLocus (F_tet4_rat a b)`, `trdeg_ℚ ℚ(pt) ≤ 2 < 3`, and at every point with
`pt (zIdx 1) ≠ 0`, `trdeg_ℚ ℚ(pt) ≤ 2 * 3 - rank(jacobian)`. -/
theorem trdeg_zeroLocus_F_tet4_rat_le_two (a : ℕ) {b : ℕ} (hb : 0 < b) {pt : Fin (2 * 3) → ℂ}
    (hpt : pt ∈ zeroLocus (F_tet4_rat a b)) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range pt)) ≤ ((2 : ℕ) : Cardinal) ∧
      (pt (zIdx (n := 3) 1) ≠ 0 →
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range pt)) ≤
          ((2 * 3 - (jacobian (F_tet4_rat a b) pt).rank : ℕ) : Cardinal)) ∧
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range pt)) < ((3 : ℕ) : Cardinal) := by
  have hle2 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range pt)) ≤ ((2 : ℕ) : Cardinal) := by
    rw [← PiTower.ExponentialFieldBarrier.trdeg_adjoin_algCl_eq,
      adjoin_QBar_zeroLocus_F_tet4_rat_eq a hb hpt]
    exact (PiTower.ExponentialFieldBarrier.trdeg_adjoin_le_card (K := ↥QBarC) (E := ℂ)
      (Set.range (tet4RatFreeCoords pt))).trans
      (by simpa using Cardinal.mk_range_le (f := tet4RatFreeCoords pt))
  refine ⟨hle2, fun hz1 => ?_, lt_of_le_of_lt hle2 (by norm_num)⟩
  exact trdeg_le_two_mul_sub_jacobian_rank (F_tet4_rat a b) pt
    (jacobian_F_tet4_rat_rank_eq_four a hb hz1).2 (by decide : 2 + 4 = 2 * 3) hle2

/-- **Target 3 Refuted via `schanuel_refutes_overdetermined_codim_one`:**
For any non-integer rational `r > 1`, `ratTowerExponentsC r` is unconditionally `ℚ`-linearly
independent, and under `SchanuelAt (ratTowerExponentsC r)` codimension-1 non-rotundity of
`V_tet4_rat` refutes `PiTower.tetration (r : ℝ) 4 = 2`. -/
theorem tet4_rat_ne_two_of_schanuel_rotundity {r : ℚ} (hr : 1 < r)
    (hnonint : ¬ ∃ m : ℤ, r = (m : ℚ))
    (hS : PiTower.SchanuelAt (ratTowerExponentsC r)) :
    PiTower.tetration (r : ℝ) 4 ≠ 2 := by
  intro htet4
  have hli : LinearIndependent ℚ (ratTowerExponentsC r) :=
    PiTower.CoupledComplexTowerRank4.linearIndependent_ofReal
      (linIndep_ratTowerExponents r hr hnonint)
  exact schanuel_refutes_overdetermined_codim_one Complex.exp
    (by unfold IsOverdeterminedCodimOne; omega)
    (zeroLocus (F_tet4_rat r.num.toNat r.den))
    (fun pt hpt => (trdeg_zeroLocus_F_tet4_rat_le_two r.num.toNat r.pos hpt).1)
    (ratTowerExponentsC r) hS hli
    (tet4_rat_solution_mem_zeroLocus hr htet4).1

/-! ### Subsection 2.4: Target 4 (`2^(2^√2) = p/q`, `n = 3`, `m = 4` Equations) -/

/-- Defining polynomial system `F_twosqrt2 p q` (`n = 3`, `m = 4` equations) for `2^(2^√2) = p/q`:
`w_0 - 2 = 0`, `z_1^2 - 2 z_0^2 = 0`, `z_2 - w_1 z_0 = 0`, `q w_2 - p = 0`. -/
noncomputable def F_twosqrt2 (p : ℤ) (q : ℕ) : Fin 4 → MvPolynomial (Fin (2 * 3)) ℂ
  | 0 => wVar (n := 3) 0 - MvPolynomial.C 2
  | 1 => zVar (n := 3) 1 ^ 2 - MvPolynomial.C 2 * zVar (n := 3) 0 ^ 2
  | 2 => zVar (n := 3) 2 - wVar (n := 3) 1 * zVar (n := 3) 0
  | 3 => MvPolynomial.C (q : ℂ) * wVar (n := 3) 2 - MvPolynomial.C (p : ℂ)

/-- Exponential variety `V_twosqrt2 p q : ExpVariety 3` for Target 4 (`2^(2^√2) = p/q`). -/
noncomputable def V_twosqrt2 (p : ℤ) (q : ℕ) : ExpVariety 3 where
  numEqns := 4
  eqns := F_twosqrt2 p q

/-- Selected 4 eliminated coordinate columns `[w_0, z_1, z_2, w_2]` for `F_twosqrt2`. -/
def twosqrt2ElimCols : Fin 4 → Fin (2 * 3)
  | 0 => wIdx (n := 3) 0
  | 1 => zIdx (n := 3) 1
  | 2 => zIdx (n := 3) 2
  | 3 => wIdx (n := 3) 2

/-- The 2 free coordinates `[z_0, w_1]` generating `ℚ(√2)(pt)` on `zeroLocus (F_twosqrt2 p q)`. -/
def twosqrt2FreeCoords {K : Type*} (pt : Fin (2 * 3) → K) : Fin 2 → K
  | 0 => pt (zIdx (n := 3) 0)
  | 1 => pt (wIdx (n := 3) 1)

/-- Complex lift of `twoTowerSqrt2Exponents` (`![log 2, √2 * log 2, 2^{√2} * log 2]`). -/
noncomputable def twoTowerSqrt2ExponentsC : Fin 3 → ℂ :=
  fun i => ((twoTowerSqrt2Exponents i : ℝ) : ℂ)

/-- Target 4 expected dimension `2 * 3 - 4 = 2 < 3` satisfies `IsOverdeterminedCodimOne 3 2`. -/
theorem V_twosqrt2_overdetermined (p : ℤ) (q : ℕ) :
    IsOverdeterminedCodimOne 3 (V_twosqrt2 p q).expectedDim := by
  dsimp [IsOverdeterminedCodimOne, V_twosqrt2, ExpVariety.expectedDim]
  omega

/-- Every hypothetical solution `(2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) = (p : ℝ) / (q : ℝ)` (`q ≠ 0`)
lies in `zeroLocus (F_twosqrt2 p q)` with `z_1 ≠ 0`. -/
theorem twosqrt2_solution_mem_zeroLocus {p : ℤ} {q : ℕ} (hq : q ≠ 0)
    (hEq : (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) = (p : ℝ) / (q : ℝ)) :
    expGraphPointC twoTowerSqrt2ExponentsC ∈ zeroLocus (F_twosqrt2 p q) ∧
      expGraphPointC twoTowerSqrt2ExponentsC (zIdx (n := 3) 1) ≠ 0 := by
  have hw0 : Complex.exp (twoTowerSqrt2ExponentsC 0) = 2 := by
    change Complex.exp ((Real.log 2 : ℝ) : ℂ) = 2
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hw1 : Complex.exp (twoTowerSqrt2ExponentsC 1) = (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) := by
    change Complex.exp (((Real.sqrt 2 * Real.log 2 : ℝ) : ℂ)) = _
    rw [← Complex.ofReal_exp, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hw2 : Complex.exp (twoTowerSqrt2ExponentsC 2) = (p : ℂ) / (q : ℂ) := by
    change Complex.exp (((((2 : ℝ) ^ Real.sqrt 2) * Real.log 2 : ℝ) : ℂ)) = (p : ℂ) / (q : ℂ)
    rw [← Complex.ofReal_exp]
    have hexp : Real.exp (((2 : ℝ) ^ Real.sqrt 2) * Real.log 2) =
        (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) := by
      conv_rhs => rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [hexp, hEq]
    push_cast; rfl
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j <;> dsimp only [F_twosqrt2]
    · simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, expGraphPointC_wIdx]
      rw [hw0, sub_self]
    · simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
        expGraphPointC_zIdx]
      have hreal : (Real.sqrt 2 * Real.log 2) ^ 2 - 2 * (Real.log 2) ^ 2 = 0 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), sub_self]
      simpa [twoTowerSqrt2ExponentsC, twoTowerSqrt2Exponents] using
        congrArg (fun x : ℝ => (x : ℂ)) hreal
    · simp only [map_sub, map_mul, MvPolynomial.eval_X, expGraphPointC_zIdx, expGraphPointC_wIdx]
      rw [hw1]
      have hz2 : twoTowerSqrt2ExponentsC 2 =
          ((((2 : ℝ) ^ Real.sqrt 2) * Real.log 2 : ℝ) : ℂ) := rfl
      have hz0 : twoTowerSqrt2ExponentsC 0 = ((Real.log 2 : ℝ) : ℂ) := rfl
      rw [hz2, hz0]
      push_cast; ring
    · simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, expGraphPointC_wIdx]
      rw [hw2, mul_div_cancel₀ _ hqC, sub_self]
  · simp only [expGraphPointC_zIdx, twoTowerSqrt2ExponentsC, twoTowerSqrt2Exponents,
      Matrix.cons_val_one, ne_eq, Complex.ofReal_eq_zero]
    exact (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.log_pos (by norm_num))).ne'

/-- Explicit `4 × 4` minor determinant of `jacobian (F_twosqrt2 p q) pt` on `twosqrt2ElimCols`
equals `2 * pt (zIdx 1) * (q : ℂ) ≠ 0` whenever `q ≠ 0` and `pt (zIdx 1) ≠ 0`. -/
theorem jacobian_F_twosqrt2_minor_det (p : ℤ) {q : ℕ} (hq : q ≠ 0) {pt : Fin (2 * 3) → ℂ}
    (hz1 : pt (zIdx (n := 3) 1) ≠ 0) :
    ((jacobian (F_twosqrt2 p q) pt).submatrix id twosqrt2ElimCols).det =
        2 * pt (zIdx (n := 3) 1) * (q : ℂ) ∧
      ((jacobian (F_twosqrt2 p q) pt).submatrix id twosqrt2ElimCols).det ≠ 0 := by
  let diagFn : Fin 4 → ℂ
    | 0 => 1
    | 1 => 2 * pt (zIdx (n := 3) 1)
    | 2 => 1
    | 3 => (q : ℂ)
  have hsub : (jacobian (F_twosqrt2 p q) pt).submatrix id twosqrt2ElimCols =
      Matrix.diagonal diagFn := by
    ext i j
    fin_cases i
    · fin_cases j <;> simp [jacobian, F_twosqrt2, twosqrt2ElimCols, diagFn, zIdx, wIdx,
        MvPolynomial.pderiv_X]
    · fin_cases j <;>
        (dsimp only [jacobian, Matrix.submatrix_apply, Matrix.of_apply, F_twosqrt2, id_eq]
         rw [map_sub, pderiv_pow]
         simp [twosqrt2ElimCols, diagFn, zIdx, wIdx, Derivation.leibniz, pderiv_pow,
           MvPolynomial.pderiv_X])
    · fin_cases j <;> simp [jacobian, F_twosqrt2, twosqrt2ElimCols, diagFn, zIdx, wIdx,
        Derivation.leibniz, MvPolynomial.pderiv_X]
    · fin_cases j <;> simp [jacobian, F_twosqrt2, twosqrt2ElimCols, diagFn, zIdx, wIdx,
        Derivation.leibniz, MvPolynomial.pderiv_X]
  rw [hsub, Matrix.det_diagonal]
  have hprod : (∏ i : Fin 4, diagFn i) = 2 * pt (zIdx (n := 3) 1) * (q : ℂ) := by
    rw [Fin.prod_univ_four]
    dsimp [diagFn]
    ring
  rw [hprod]
  exact ⟨rfl, mul_ne_zero (mul_ne_zero two_ne_zero hz1) (Nat.cast_ne_zero.mpr hq)⟩

/-- **Target 4 Jacobian Full Rank (`rank = 4`):**
Whenever `q ≠ 0` and `pt (zIdx 1) ≠ 0`, `jacobian (F_twosqrt2 p q) pt` has `4` linearly independent
rows and exact rank `4`. -/
theorem jacobian_F_twosqrt2_rank_eq_four (p : ℤ) {q : ℕ} (hq : q ≠ 0) {pt : Fin (2 * 3) → ℂ}
    (hz1 : pt (zIdx (n := 3) 1) ≠ 0) :
    LinearIndependent ℂ (jacobian (F_twosqrt2 p q) pt).row ∧
      (jacobian (F_twosqrt2 p q) pt).rank = 4 :=
  jacobian_rank_eq_of_minor_det_ne_zero (F_twosqrt2 p q) pt twosqrt2ElimCols
    (jacobian_F_twosqrt2_minor_det p hq hz1).2

/-- **Target 4 `ℚ(√2)`-Elimination (`2` Generators):**
For `q ≠ 0` and EVERY `pt ∈ zeroLocus (F_twosqrt2 p q)`, `ℚ(√2)(z_0..z_2, w_0..w_2)` is generated
over `ℚ(√2)` by ONLY the `2` elements `{z_0, w_1}`. -/
theorem adjoin_QSqrt2_zeroLocus_F_twosqrt2_eq {p : ℤ} {q : ℕ} (hq : q ≠ 0)
    {pt : Fin (2 * 3) → ℂ} (hpt : pt ∈ zeroLocus (F_twosqrt2 p q)) :
    IntermediateField.adjoin ↥QSqrt2 (Set.range pt) =
      IntermediateField.adjoin ↥QSqrt2 (Set.range (twosqrt2FreeCoords pt)) := by
  let G := IntermediateField.adjoin ↥QSqrt2 (Set.range (twosqrt2FreeCoords pt))
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    have hsqrt2 : (Real.sqrt 2 : ℂ) ∈ G :=
      G.algebraMap_mem ⟨(Real.sqrt 2 : ℂ), IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    have hz0 : pt (zIdx (n := 3) 0) ∈ G := IntermediateField.subset_adjoin ↥QSqrt2 _ ⟨0, rfl⟩
    have hw1 : pt (wIdx (n := 3) 1) ∈ G := IntermediateField.subset_adjoin ↥QSqrt2 _ ⟨1, rfl⟩
    have h0 : pt (wIdx (n := 3) 0) = 2 :=
      sub_eq_zero.mp (by simpa [F_twosqrt2] using hpt 0)
    have h1 : pt (zIdx (n := 3) 1) ^ 2 - 2 * pt (zIdx (n := 3) 0) ^ 2 = 0 := by
      simpa [F_twosqrt2] using hpt 1
    have h2 : pt (zIdx (n := 3) 2) = pt (wIdx (n := 3) 1) * pt (zIdx (n := 3) 0) :=
      sub_eq_zero.mp (by simpa [F_twosqrt2] using hpt 2)
    have h3 : (q : ℂ) * pt (wIdx (n := 3) 2) - (p : ℂ) = 0 := by simpa [F_twosqrt2] using hpt 3
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have hw2_eq : pt (wIdx (n := 3) 2) = (p : ℂ) / (q : ℂ) := by
      rw [eq_div_iff hqC, mul_comm]
      exact sub_eq_zero.mp h3
    have hz1 : pt (zIdx (n := 3) 1) ∈ G := by
      have hsq2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
        norm_cast; exact Real.sq_sqrt (by norm_num)
      have hfac : (pt (zIdx (n := 3) 1) - (Real.sqrt 2 : ℂ) * pt (zIdx (n := 3) 0)) *
          (pt (zIdx (n := 3) 1) + (Real.sqrt 2 : ℂ) * pt (zIdx (n := 3) 0)) = 0 := by
        calc (pt (zIdx (n := 3) 1) - (Real.sqrt 2 : ℂ) * pt (zIdx (n := 3) 0)) *
              (pt (zIdx (n := 3) 1) + (Real.sqrt 2 : ℂ) * pt (zIdx (n := 3) 0))
            = pt (zIdx (n := 3) 1) ^ 2 - ((Real.sqrt 2 : ℂ)) ^ 2 * pt (zIdx (n := 3) 0) ^ 2 := by ring
          _ = pt (zIdx (n := 3) 1) ^ 2 - 2 * pt (zIdx (n := 3) 0) ^ 2 := by rw [hsq2]
          _ = 0 := h1
      rcases mul_eq_zero.mp hfac with hminus | hplus
      · rw [sub_eq_zero.mp hminus]
        exact G.mul_mem hsqrt2 hz0
      · rw [eq_neg_of_add_eq_zero_left hplus]
        exact G.neg_mem (G.mul_mem hsqrt2 hz0)
    rintro x ⟨k, rfl⟩
    rcases eq_zIdx_or_wIdx k with (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hz0
      · exact hz1
      · change pt (zIdx (n := 3) 2) ∈ G; rw [h2]; exact G.mul_mem hw1 hz0
    · fin_cases i
      · change pt (wIdx (n := 3) 0) ∈ G; rw [h0]; simp
      · exact hw1
      · change pt (wIdx (n := 3) 2) ∈ G; rw [hw2_eq]; exact G.div_mem (G.intCast_mem p) (G.natCast_mem q)
  · apply IntermediateField.adjoin.mono
    rintro x ⟨i, rfl⟩
    fin_cases i <;> exact ⟨_, rfl⟩

/-- **Target 4 Codimension-1 Bound (`trdeg ≤ 2 = 2*3 - rank < 3 = n`):**
For `q ≠ 0` and `pt ∈ zeroLocus (F_twosqrt2 p q)`, `trdeg_ℚ ℚ(pt) ≤ 2 = 2 * 3 - rank(jacobian) < 3`. -/
theorem trdeg_zeroLocus_F_twosqrt2_le_two {p : ℤ} {q : ℕ} (hq : q ≠ 0) {pt : Fin (2 * 3) → ℂ}
    (hpt : pt ∈ zeroLocus (F_twosqrt2 p q)) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range pt)) ≤ ((2 : ℕ) : Cardinal) ∧
      (pt (zIdx (n := 3) 1) ≠ 0 →
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range pt)) ≤
          ((2 * 3 - (jacobian (F_twosqrt2 p q) pt).rank : ℕ) : Cardinal)) ∧
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range pt)) < ((3 : ℕ) : Cardinal) := by
  have hle2 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range pt)) ≤ ((2 : ℕ) : Cardinal) :=
    trdeg_le_of_adjoin_algBase_eq QSqrt2 pt (twosqrt2FreeCoords pt)
      (adjoin_QSqrt2_zeroLocus_F_twosqrt2_eq hq hpt)
  refine ⟨hle2, fun hz1 => ?_, lt_of_le_of_lt hle2 (by norm_num)⟩
  exact trdeg_le_two_mul_sub_jacobian_rank (F_twosqrt2 p q) pt
    (jacobian_F_twosqrt2_rank_eq_four p hq hz1).2 (by decide : 2 + 4 = 2 * 3) hle2

/-- **Target 4 Refuted via `schanuel_refutes_overdetermined_codim_one`:**
Under `SchanuelAt twoTowerSqrt2ExponentsC` (with zero linear-independence assumption, since
`linIndep_twoTowerSqrt2Exponents` holds unconditionally by Gelfond–Schneider), codimension-1
non-rotundity of `V_twosqrt2` implies `Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))`. -/
theorem twosqrt2_irrational_of_schanuel_rotundity
    (hS : PiTower.SchanuelAt twoTowerSqrt2ExponentsC) :
    Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) := by
  rintro ⟨r, hr⟩
  have hq : r.den ≠ 0 := r.den_ne_zero
  have hEq : (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) = (r.num : ℝ) / (r.den : ℝ) := by
    rw [← hr, Rat.cast_def]
  have hli : LinearIndependent ℚ twoTowerSqrt2ExponentsC :=
    PiTower.CoupledComplexTowerRank4.linearIndependent_ofReal linIndep_twoTowerSqrt2Exponents
  exact schanuel_refutes_overdetermined_codim_one Complex.exp
    (by unfold IsOverdeterminedCodimOne; omega)
    (zeroLocus (F_twosqrt2 r.num r.den))
    (fun pt hpt => (trdeg_zeroLocus_F_twosqrt2_le_two hq hpt).1)
    twoTowerSqrt2ExponentsC hS hli
    (twosqrt2_solution_mem_zeroLocus hq hEq).1

/-! ## Section 3: Exact-Dimension Rotund Positive Decoys (`dim = n`) in `ℂ` and Exponential Fields -/

/-! ### Subsection 3.1: Decoy A (`superRoot4 N` Without `i * π`, `n = 4`, `m = 4` Equations) -/

/-- Rational polynomial system `F_decoyA_rat N` (`n = 4`, `m = 4` equations) for `superRoot4 N`
without `i * π` (evaluable in any characteristic-zero field `K`):
`z_1 - w_0 z_0 = 0`, `z_2 - w_1 z_0 = 0`, `z_3 - w_2 z_0 = 0`, `w_3 - N = 0`. -/
noncomputable def F_decoyA_rat (N : ℤ) : Fin 4 → MvPolynomial (Fin (2 * 4)) ℚ
  | 0 => zVar (n := 4) 1 - wVar (n := 4) 0 * zVar (n := 4) 0
  | 1 => zVar (n := 4) 2 - wVar (n := 4) 1 * zVar (n := 4) 0
  | 2 => zVar (n := 4) 3 - wVar (n := 4) 2 * zVar (n := 4) 0
  | 3 => wVar (n := 4) 3 - MvPolynomial.C (N : ℚ)

/-- Complex polynomial system `F_decoyA N` (`n = 4`, `m = 4` equations) for Decoy A:
`z_1 - w_0 z_0 = 0`, `z_2 - w_1 z_0 = 0`, `z_3 - w_2 z_0 = 0`, `w_3 - N = 0`. -/
noncomputable def F_decoyA (N : ℤ) : Fin 4 → MvPolynomial (Fin (2 * 4)) ℂ
  | 0 => zVar (n := 4) 1 - wVar (n := 4) 0 * zVar (n := 4) 0
  | 1 => zVar (n := 4) 2 - wVar (n := 4) 1 * zVar (n := 4) 0
  | 2 => zVar (n := 4) 3 - wVar (n := 4) 2 * zVar (n := 4) 0
  | 3 => wVar (n := 4) 3 - MvPolynomial.C (N : ℂ)

/-- Exponential variety `V_decoyA N : ExpVariety 4` for Decoy A (`superRoot4 N` without `i * π`). -/
noncomputable def V_decoyA (N : ℤ) : ExpVariety 4 where
  numEqns := 4
  eqns := F_decoyA N

/-- Selected 4 eliminated coordinate columns `[z_1, z_2, z_3, w_3]` for Decoy A. -/
def decoyAElimCols : Fin 4 → Fin (2 * 4)
  | 0 => zIdx (n := 4) 1
  | 1 => zIdx (n := 4) 2
  | 2 => zIdx (n := 4) 3
  | 3 => wIdx (n := 4) 3

/-- The 4 free coordinates `[z_0, w_0, w_1, w_2]` generating `ℚ(pt)` on Decoy A. -/
def decoyAFreeCoords {K : Type*} (pt : Fin (2 * 4) → K) : Fin 4 → K
  | 0 => pt (zIdx (n := 4) 0)
  | 1 => pt (wIdx (n := 4) 0)
  | 2 => pt (wIdx (n := 4) 1)
  | 3 => pt (wIdx (n := 4) 2)

/-- **Decoy A Exact-Dimension Rotundity (`2n - m = 4 = n`):**
Dropping `i * π` leaves `n = 4` and `m = 4` equations, so `2 * 4 - 4 = 4 = n`. -/
theorem V_decoyA_exact_dimension_rotund (N : ℤ) :
    (V_decoyA N).expectedDim = 4 ∧ IsExactDimensionRotund 4 (V_decoyA N).expectedDim :=
  ⟨rfl, rfl⟩

/-- Explicit `4 × 4` minor of `jacobian (F_decoyA N) pt` on `decoyAElimCols` equals `1`. -/
theorem jacobian_F_decoyA_minor_det (N : ℤ) (pt : Fin (2 * 4) → ℂ) :
    ((jacobian (F_decoyA N) pt).submatrix id decoyAElimCols).det = 1 ∧
      ((jacobian (F_decoyA N) pt).submatrix id decoyAElimCols).det ≠ 0 := by
  have hsub : (jacobian (F_decoyA N) pt).submatrix id decoyAElimCols = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jacobian, F_decoyA, decoyAElimCols, zIdx, wIdx, Derivation.leibniz,
        MvPolynomial.pderiv_X]
  rw [hsub, Matrix.det_one]
  exact ⟨rfl, one_ne_zero⟩

/-- **Decoy A Jacobian Rank `= 4` & Local Codimension Bound `= 4 = n`:**
At every point `pt`, `(jacobian (F_decoyA N) pt).rank = 4` and `2 * 4 - rank = 4 = n`. -/
theorem jacobian_F_decoyA_rank_eq_four (N : ℤ) (pt : Fin (2 * 4) → ℂ) :
    LinearIndependent ℂ (jacobian (F_decoyA N) pt).row ∧
      (jacobian (F_decoyA N) pt).rank = 4 ∧
      IsExactDimensionRotund 4 (2 * 4 - (jacobian (F_decoyA N) pt).rank) := by
  obtain ⟨hli, hrank⟩ := jacobian_rank_eq_of_minor_det_ne_zero (F_decoyA N) pt decoyAElimCols
    (jacobian_F_decoyA_minor_det N pt).2
  refine ⟨hli, hrank, ?_⟩
  rw [hrank]
  rfl

/-- Exact `ℚ`-generation `ℚ(pt) = ℚ(z_0, w_0, w_1, w_2)` for Decoy A in any char-0 field `K`. -/
theorem adjoin_zeroLocusOver_F_decoyA_eq {K : Type} [Field K] [CharZero K] {N : ℤ}
    {pt : Fin (2 * 4) → K} (hpt : pt ∈ zeroLocusOver (F_decoyA_rat N)) :
    IntermediateField.adjoin ℚ (Set.range pt) =
      IntermediateField.adjoin ℚ (Set.range (decoyAFreeCoords pt)) := by
  let G := IntermediateField.adjoin ℚ (Set.range (decoyAFreeCoords pt))
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    have hz0 : pt (zIdx (n := 4) 0) ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have hw0 : pt (wIdx (n := 4) 0) ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
    have hw1 : pt (wIdx (n := 4) 1) ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩
    have hw2 : pt (wIdx (n := 4) 2) ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨3, rfl⟩
    have h0 : pt (zIdx (n := 4) 1) = pt (wIdx (n := 4) 0) * pt (zIdx (n := 4) 0) :=
      sub_eq_zero.mp (by simpa [F_decoyA_rat] using hpt 0)
    have h1 : pt (zIdx (n := 4) 2) = pt (wIdx (n := 4) 1) * pt (zIdx (n := 4) 0) :=
      sub_eq_zero.mp (by simpa [F_decoyA_rat] using hpt 1)
    have h2 : pt (zIdx (n := 4) 3) = pt (wIdx (n := 4) 2) * pt (zIdx (n := 4) 0) :=
      sub_eq_zero.mp (by simpa [F_decoyA_rat] using hpt 2)
    have h3 : pt (wIdx (n := 4) 3) = (N : K) :=
      sub_eq_zero.mp (by simpa [F_decoyA_rat] using hpt 3)
    rintro x ⟨k, rfl⟩
    rcases eq_zIdx_or_wIdx k with (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hz0
      · change pt (zIdx (n := 4) 1) ∈ G; rw [h0]; exact G.mul_mem hw0 hz0
      · change pt (zIdx (n := 4) 2) ∈ G; rw [h1]; exact G.mul_mem hw1 hz0
      · change pt (zIdx (n := 4) 3) ∈ G; rw [h2]; exact G.mul_mem hw2 hz0
    · fin_cases i
      · exact hw0
      · exact hw1
      · exact hw2
      · change pt (wIdx (n := 4) 3) ∈ G; rw [h3]; exact G.intCast_mem N
  · apply IntermediateField.adjoin.mono
    rintro x ⟨i, rfl⟩
    fin_cases i <;> exact ⟨_, rfl⟩

/-- **Decoy A Unconditional Realization (`trdeg = 4 = n`) in an Algebraically Closed Exponential Field:**
For every integer `N ≥ 2`, there exists unconditionally (zero conjectures) an algebraically closed
characteristic-zero exponential field `(K, E)` satisfying zero-defect Schanuel on ALL `k`-tuples
with `k ≤ 4`, together with a `ℚ`-linearly independent 4-tuple `z₄ : Fin 4 → K` such that
`(z₄, E ∘ z₄) ∈ zeroLocusOver (F_decoyA_rat N)` and `trdeg_ℚ ℚ(z₄, E ∘ z₄) = 4 = n`. -/
theorem decoyA_unconditional_algClosed_expField_trdeg_four (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (E : K → Kˣ) (z₄ : Fin 4 → K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      (∀ (k : ℕ), k ≤ 4 → ∀ (lam : Fin k → K),
        ExpFieldSchanuelAt (fun x => ((E x : Kˣ) : K)) lam) ∧
      LinearIndependent ℚ z₄ ∧
      pairPoint z₄ (fun i => ((E (z₄ i) : Kˣ) : K)) ∈ zeroLocusOver (F_decoyA_rat N) ∧
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range (pairPoint z₄ (fun i => ((E (z₄ i) : Kˣ) : K))))) =
        ((4 : ℕ) : Cardinal) := by
  obtain ⟨K, i1, i2, i3, _, E, i_K, g, D₀, h0, hadd, hsurj, _, hg_ind, hEv, hy_ind, hD, hpred⟩ :=
    tower_barrier_core 2 N (by omega)
  let ℓ : K := g 0
  let b_K : K := g 1
  let w₂ : K := g 2
  let w₃ : K := g 3
  have hE1 : ((E ℓ : Kˣ) : K) = b_K := by
    simpa [towerY, towerEv, towerXn, ℓ, b_K] using hEv 1
  have hE2 : ((E (b_K * ℓ) : Kˣ) : K) = w₂ := by
    simpa [towerY, towerEv, towerXn, ℓ, b_K, w₂] using hEv 2
  have hE3 : ((E (w₂ * ℓ) : Kˣ) : K) = w₃ := by
    simpa [towerY, towerEv, towerXn, ℓ, w₂, w₃] using hEv 3
  have hE4 : ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) := by
    simpa [towerY, towerEv, towerXn, ℓ, w₃] using hEv 4
  let z₄ : Fin 4 → K := ![ℓ, b_K * ℓ, w₂ * ℓ, w₃ * ℓ]
  have hz4_comp : z₄ = (towerY i_K g) ∘ Fin.succ := by
    ext j; fin_cases j <;> simp [z₄, towerY, towerXn, ℓ, b_K, w₂, w₃]
  have hz4_li : LinearIndependent ℚ z₄ := by
    rw [hz4_comp]
    exact hy_ind.comp Fin.succ (Fin.succ_injective 4)
  have hrankD : Module.finrank ℚ D₀ = 5 := by
    rw [hD, finrank_span_eq_card hy_ind, Fintype.card_fin]
  have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
  have hUp4 : PiTower.AsymmetricGelfondAndBarrierLw.SatisfiesSchanuelPredimUpTo K E 4 :=
    PiTower.AsymmetricGelfondAndBarrierLw.satisfiesSchanuelPredimUpTo_of_predim_avoiding_subspace
      E D₀ (by omega) hpred
  have hTuple4 := schanuelTuple_of_predimUpTo h0 hadd hUp4
  let pt := pairPoint z₄ (fun i => ((E (z₄ i) : Kˣ) : K))
  have hmem : pt ∈ zeroLocusOver (F_decoyA_rat N) := by
    intro j
    fin_cases j <;> dsimp only [F_decoyA_rat]
    · simp [pt, z₄, hE1]
    · simp [pt, z₄, hE2]
    · simp [pt, z₄, hE3]
    · simp [pt, z₄, hE4]
  have hfree_eq : decoyAFreeCoords pt = g := by
    ext j
    fin_cases j <;> simp [decoyAFreeCoords, pt, z₄, hE1, hE2, hE3, ℓ, b_K, w₂, w₃]
  have htr_eq : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range pt)) =
      ((4 : ℕ) : Cardinal) := by
    rw [adjoin_zeroLocusOver_F_decoyA_eq hmem, hfree_eq]
    exact trdeg_adjoin_eq_of_algIndep g hg_ind
  refine ⟨K, i1, i2, i3, E, z₄, h0, hadd, hsurj, ?_, hz4_li, hmem, htr_eq⟩
  intro k hk lam hli
  exact hTuple4 k hk lam hli

/-- Real 4-tuple `[log b, b * log b, ^2 b * log b, ^3 b * log b]` and its complex lift for Decoy A. -/
noncomputable def decoyARealExponents (b : ℝ) : Fin 4 → ℝ :=
  ![Real.log b, b * Real.log b, PiTower.tetration b 2 * Real.log b,
    PiTower.tetration b 3 * Real.log b]

noncomputable def decoyAComplexExponents (b : ℝ) : Fin 4 → ℂ :=
  fun i => ((decoyARealExponents b i : ℝ) : ℂ)

/-- **Decoy A Real & Complex Realization (`trdeg = 4 = n`) Under `RealSchanuelProp 4`:**
For every integer `N` strictly between `^4 3` and `^4 4`, there exists a unique real fourth
super-root `b ∈ (3, 4)` (`tetration b 4 = N`) whose complex graph point lies in
`zeroLocus (F_decoyA N)`, and under `RealSchanuelProp 4` it has `LinearIndependent ℚ (decoyAComplexExponents b)`
and **exact `trdeg_ℚ ℚ(expGraphPointC (decoyAComplexExponents b)) = 4 = n`**. -/
theorem decoyA_real_and_complex_trdeg_four_of_realSchanuel4
    (hRS4 : RealSchanuelProp 4) (N : ℤ)
    (h3 : PiTower.tetration 3 4 < (N : ℝ))
    (h4 : (N : ℝ) < PiTower.tetration 4 4) :
    ∃! b : ℝ, 3 < b ∧ b < 4 ∧ PiTower.tetration b 4 = (N : ℝ) ∧
      Transcendental ℚ b ∧
      LinearIndependent ℚ (decoyAComplexExponents b) ∧
      expGraphPointC (decoyAComplexExponents b) ∈ zeroLocus (F_decoyA N) ∧
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range (expGraphPointC (decoyAComplexExponents b)))) =
        ((4 : ℕ) : Cardinal) := by
  have hRS3 : RealSchanuelProp 3 := realSchanuel_antitone (by decide : 3 ≤ 4) hRS4
  have hRS2 : RealSchanuelProp 2 := realSchanuel_antitone (by decide : 2 ≤ 4) hRS4
  have h3' : PiTower.FrozenRound4.tetration 3 4 < (N : ℝ) := by
    rwa [← PiTower.CoupledComplexTowerRank4.tetration_eq_frozenRound4]
  have h4' : (N : ℝ) < PiTower.FrozenRound4.tetration 4 4 := by
    rwa [← PiTower.CoupledComplexTowerRank4.tetration_eq_frozenRound4]
  obtain ⟨b, ⟨hb3, hb4, hbtet4⟩, huniq⟩ :=
    PiTower.RealSuperRootBarrier.existsUnique_superroot_in_three_four N h3' h4'
  have hb1 : 1 < b := by linarith
  have hb_pos : 0 < b := lt_trans zero_lt_one hb1
  have hb_nonint : ¬ ∃ m : ℤ, b = (m : ℝ) := by
    rintro ⟨m, rfl⟩
    have hm3 : (3 : ℤ) < m := by exact_mod_cast hb3
    have hm4 : m < 4 := by exact_mod_cast hb4
    omega
  have hN2 : 2 ≤ N := by
    have hN3 : (3 : ℝ) < (N : ℝ) :=
      lt_trans PiTower.RealSuperRootBarrier.three_lt_tetration_three_four h3'
    have hN3Z : (3 : ℤ) < N := by exact_mod_cast hN3
    omega
  obtain ⟨hlin_r4, htr_r4, _, htrans⟩ :=
    PiTower.RealSuperRootBarrier.superroot_schanuel_transcendental hb1 hb_nonint hN2 hbtet4
      (hRS2 _) (hRS3 _) (hRS4 _) (hRS3 _) (hRS3 _)
  have hbtet4_def : PiTower.tetration b 4 = (N : ℝ) := by
    rwa [PiTower.CoupledComplexTowerRank4.tetration_eq_frozenRound4]
  have hy_eq : decoyARealExponents b =
      ![Real.log b, b * Real.log b, PiTower.FrozenRound4.tetration b 2 * Real.log b,
        PiTower.FrozenRound4.tetration b 3 * Real.log b] := by
    ext i; fin_cases i
    · rfl
    · rfl
    · change PiTower.tetration b 2 * Real.log b = PiTower.FrozenRound4.tetration b 2 * Real.log b
      rw [PiTower.CoupledComplexTowerRank4.tetration_eq_frozenRound4]
    · change PiTower.tetration b 3 * Real.log b = PiTower.FrozenRound4.tetration b 3 * Real.log b
      rw [PiTower.CoupledComplexTowerRank4.tetration_eq_frozenRound4]
  have hlinR : LinearIndependent ℚ (decoyARealExponents b) := hy_eq ▸ hlin_r4
  have hlinC : LinearIndependent ℚ (decoyAComplexExponents b) :=
    PiTower.CoupledComplexTowerRank4.linearIndependent_ofReal hlinR
  have hw0 : Complex.exp (decoyAComplexExponents b 0) = (b : ℂ) := by
    change Complex.exp ((Real.log b : ℝ) : ℂ) = (b : ℂ)
    rw [← Complex.ofReal_exp, Real.exp_log hb_pos]
  have hw1 : Complex.exp (decoyAComplexExponents b 1) = (PiTower.tetration b 2 : ℂ) := by
    change Complex.exp (((b * Real.log b : ℝ) : ℂ)) = _
    rw [← Complex.ofReal_exp]
    have h : Real.exp (b * Real.log b) = PiTower.tetration b 2 := by
      have h0 := (PiTower.tetration_exp_log hb_pos 1).symm
      rwa [PiTower.tetration_one] at h0
    exact congrArg (fun x : ℝ => (x : ℂ)) h
  have hw2 : Complex.exp (decoyAComplexExponents b 2) = (PiTower.tetration b 3 : ℂ) := by
    change Complex.exp (((PiTower.tetration b 2 * Real.log b : ℝ) : ℂ)) = _
    rw [← Complex.ofReal_exp, (PiTower.tetration_exp_log hb_pos 2).symm]
  have hw3 : Complex.exp (decoyAComplexExponents b 3) = (N : ℂ) := by
    change Complex.exp (((PiTower.tetration b 3 * Real.log b : ℝ) : ℂ)) = (N : ℂ)
    rw [← Complex.ofReal_exp, (PiTower.tetration_exp_log hb_pos 3).symm, hbtet4_def]
    norm_cast
  have hmemC : expGraphPointC (decoyAComplexExponents b) ∈ zeroLocus (F_decoyA N) := by
    intro j
    fin_cases j <;> dsimp only [F_decoyA]
    · simp only [map_sub, map_mul, MvPolynomial.eval_X, expGraphPointC_zIdx, expGraphPointC_wIdx]
      rw [hw0]; simp [decoyAComplexExponents, decoyARealExponents]
    · simp only [map_sub, map_mul, MvPolynomial.eval_X, expGraphPointC_zIdx, expGraphPointC_wIdx]
      rw [hw1]; simp [decoyAComplexExponents, decoyARealExponents]
    · simp only [map_sub, map_mul, MvPolynomial.eval_X, expGraphPointC_zIdx, expGraphPointC_wIdx]
      rw [hw2]; simp [decoyAComplexExponents, decoyARealExponents]
    · simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, expGraphPointC_wIdx]
      rw [hw3, sub_self]
  have hmemOver : expGraphPointC (decoyAComplexExponents b) ∈ zeroLocusOver (F_decoyA_rat N) := by
    intro j
    fin_cases j <;> dsimp only [F_decoyA_rat]
    · simp only [map_sub, map_mul, MvPolynomial.aeval_X, expGraphPointC_zIdx, expGraphPointC_wIdx]
      rw [hw0]; simp [decoyAComplexExponents, decoyARealExponents]
    · simp only [map_sub, map_mul, MvPolynomial.aeval_X, expGraphPointC_zIdx, expGraphPointC_wIdx]
      rw [hw1]; simp [decoyAComplexExponents, decoyARealExponents]
    · simp only [map_sub, map_mul, MvPolynomial.aeval_X, expGraphPointC_zIdx, expGraphPointC_wIdx]
      rw [hw2]; simp [decoyAComplexExponents, decoyARealExponents]
    · simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, expGraphPointC_wIdx]
      rw [hw3]; simp
  have hle4 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range (expGraphPointC (decoyAComplexExponents b)))) ≤ ((4 : ℕ) : Cardinal) := by
    rw [adjoin_zeroLocusOver_F_decoyA_eq hmemOver]
    exact (PiTower.ExponentialFieldBarrier.trdeg_adjoin_le_card (K := ℚ) (E := ℂ) _).trans
      (Cardinal.mk_range_le.trans (by simp))
  let FR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ
    (Set.range (decoyARealExponents b) ∪ Set.range (Real.exp ∘ decoyARealExponents b))
  let FC : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ
    (Set.range (expGraphPointC (decoyAComplexExponents b)))
  have htrFR : Algebra.trdeg ℚ ↥FR = ((4 : ℕ) : Cardinal) := by
    have hset : Set.range (decoyARealExponents b) ∪ Set.range (Real.exp ∘ decoyARealExponents b) =
        Set.range ![Real.log b, b * Real.log b, PiTower.FrozenRound4.tetration b 2 * Real.log b,
          PiTower.FrozenRound4.tetration b 3 * Real.log b] ∪
        Set.range (Real.exp ∘ ![Real.log b, b * Real.log b,
          PiTower.FrozenRound4.tetration b 2 * Real.log b,
          PiTower.FrozenRound4.tetration b 3 * Real.log b]) := by
      rw [hy_eq]
    exact (congrArg (fun S => Algebra.trdeg ℚ ↥(IntermediateField.adjoin ℚ S)) hset).trans htr_r4
  let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hsub : FR ≤ FC.comap ι := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · change ((decoyARealExponents b i : ℝ) : ℂ) ∈ FC
      exact IntermediateField.subset_adjoin ℚ _ ⟨zIdx i, by simp [decoyAComplexExponents]⟩
    · change ((Real.exp (decoyARealExponents b i) : ℝ) : ℂ) ∈ FC
      refine IntermediateField.subset_adjoin ℚ _ ⟨wIdx i, ?_⟩
      simp [decoyAComplexExponents, Complex.ofReal_exp]
  let ψ : ↥FR →ₐ[ℚ] ↥FC :=
    { toFun := fun x => ⟨ι x.1, hsub x.2⟩
      map_one' := Subtype.ext ι.map_one
      map_mul' := fun x y => Subtype.ext (ι.map_mul x.1 y.1)
      map_zero' := Subtype.ext ι.map_zero
      map_add' := fun x y => Subtype.ext (ι.map_add x.1 y.1)
      commutes' := fun q => Subtype.ext (ι.commutes q) }
  have hψ_inj : Function.Injective ψ := fun x y hxy =>
    Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val hxy))
  have hge4 : ((4 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ ↥FC := by
    calc ((4 : ℕ) : Cardinal) = Algebra.trdeg ℚ ↥FR := htrFR.symm
      _ ≤ Algebra.trdeg ℚ ↥FC := trdeg_le_of_injective ψ hψ_inj
  have htrFC : Algebra.trdeg ℚ ↥FC = ((4 : ℕ) : Cardinal) := le_antisymm hle4 hge4
  refine ⟨b, ⟨hb3, hb4, hbtet4_def, htrans, hlinC, hmemC, htrFC⟩, ?_⟩
  rintro s ⟨hs3, hs4, hstet4, _⟩
  apply huniq s
  refine ⟨hs3, hs4, ?_⟩
  rwa [← PiTower.CoupledComplexTowerRank4.tetration_eq_frozenRound4]

/-! ### Subsection 3.2: Decoy B (`r_0^{r_0} = 36` Without `i * π`, `n = 2`, `m = 2` Equations) -/

/-- Rational polynomial system `F_decoyB_rat` (`n = 2`, `m = 2` equations) for `r_0^{r_0} = 36`
without `i * π`:
`z_1 - w_0 z_0 = 0`, `w_1 - 36 = 0`. -/
noncomputable def F_decoyB_rat : Fin 2 → MvPolynomial (Fin (2 * 2)) ℚ
  | 0 => zVar (n := 2) 1 - wVar (n := 2) 0 * zVar (n := 2) 0
  | 1 => wVar (n := 2) 1 - MvPolynomial.C 36

/-- Complex polynomial system `F_decoyB` (`n = 2`, `m = 2` equations) for Decoy B:
`z_1 - w_0 z_0 = 0`, `w_1 - 36 = 0`. -/
noncomputable def F_decoyB : Fin 2 → MvPolynomial (Fin (2 * 2)) ℂ
  | 0 => zVar (n := 2) 1 - wVar (n := 2) 0 * zVar (n := 2) 0
  | 1 => wVar (n := 2) 1 - MvPolynomial.C 36

/-- Exponential variety `V_decoyB : ExpVariety 2` for Decoy B (`r_0^{r_0} = 36` without `i * π`). -/
noncomputable def V_decoyB : ExpVariety 2 where
  numEqns := 2
  eqns := F_decoyB

/-- Selected 2 eliminated coordinate columns `[z_1, w_1]` for Decoy B. -/
def decoyBElimCols : Fin 2 → Fin (2 * 2)
  | 0 => zIdx (n := 2) 1
  | 1 => wIdx (n := 2) 1

/-- The 2 free coordinates `[z_0, w_0]` generating `ℚ(pt)` on Decoy B. -/
def decoyBFreeCoords {K : Type*} (pt : Fin (2 * 2) → K) : Fin 2 → K
  | 0 => pt (zIdx (n := 2) 0)
  | 1 => pt (wIdx (n := 2) 0)

/-- **Decoy B Exact-Dimension Rotundity (`2n - m = 2 = n`):**
Dropping `i * π` leaves `n = 2` and `m = 2` equations, so `2 * 2 - 2 = 2 = n`. -/
theorem V_decoyB_exact_dimension_rotund :
    V_decoyB.expectedDim = 2 ∧ IsExactDimensionRotund 2 V_decoyB.expectedDim :=
  ⟨rfl, rfl⟩

/-- Explicit `2 × 2` minor of `jacobian F_decoyB pt` on `decoyBElimCols` equals `1`. -/
theorem jacobian_F_decoyB_minor_det (pt : Fin (2 * 2) → ℂ) :
    ((jacobian F_decoyB pt).submatrix id decoyBElimCols).det = 1 ∧
      ((jacobian F_decoyB pt).submatrix id decoyBElimCols).det ≠ 0 := by
  have hsub : (jacobian F_decoyB pt).submatrix id decoyBElimCols = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jacobian, F_decoyB, decoyBElimCols, zIdx, wIdx, Derivation.leibniz,
        MvPolynomial.pderiv_X]
  rw [hsub, Matrix.det_one]
  exact ⟨rfl, one_ne_zero⟩

/-- **Decoy B Jacobian Rank `= 2` & Local Codimension Bound `= 2 = n`:**
At every point `pt`, `(jacobian F_decoyB pt).rank = 2` and `2 * 2 - rank = 2 = n`. -/
theorem jacobian_F_decoyB_rank_eq_two (pt : Fin (2 * 2) → ℂ) :
    LinearIndependent ℂ (jacobian F_decoyB pt).row ∧
      (jacobian F_decoyB pt).rank = 2 ∧
      IsExactDimensionRotund 2 (2 * 2 - (jacobian F_decoyB pt).rank) := by
  obtain ⟨hli, hrank⟩ := jacobian_rank_eq_of_minor_det_ne_zero F_decoyB pt decoyBElimCols
    (jacobian_F_decoyB_minor_det pt).2
  refine ⟨hli, hrank, ?_⟩
  rw [hrank]
  rfl

/-- Exact `ℚ`-generation `ℚ(pt) = ℚ(z_0, w_0)` for Decoy B in any characteristic-zero field `K`. -/
theorem adjoin_zeroLocusOver_F_decoyB_eq {K : Type} [Field K] [CharZero K]
    {pt : Fin (2 * 2) → K} (hpt : pt ∈ zeroLocusOver F_decoyB_rat) :
    IntermediateField.adjoin ℚ (Set.range pt) =
      IntermediateField.adjoin ℚ (Set.range (decoyBFreeCoords pt)) := by
  let G := IntermediateField.adjoin ℚ (Set.range (decoyBFreeCoords pt))
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    have hz0 : pt (zIdx (n := 2) 0) ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have hw0 : pt (wIdx (n := 2) 0) ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
    have h0 : pt (zIdx (n := 2) 1) = pt (wIdx (n := 2) 0) * pt (zIdx (n := 2) 0) :=
      sub_eq_zero.mp (by simpa [F_decoyB_rat] using hpt 0)
    have h1 : pt (wIdx (n := 2) 1) = 36 :=
      sub_eq_zero.mp (by simpa [F_decoyB_rat] using hpt 1)
    rintro x ⟨k, rfl⟩
    rcases eq_zIdx_or_wIdx k with (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hz0
      · change pt (zIdx (n := 2) 1) ∈ G; rw [h0]; exact G.mul_mem hw0 hz0
    · fin_cases i
      · exact hw0
      · change pt (wIdx (n := 2) 1) ∈ G; rw [h1]; simp
  · apply IntermediateField.adjoin.mono
    rintro x ⟨i, rfl⟩
    fin_cases i <;> exact ⟨_, rfl⟩

/-- **Decoy B Unconditional Realization (`trdeg = 2 = n`) in an Algebraically Closed Exponential Field:**
Unconditionally (zero conjectures), there exists an algebraically closed characteristic-zero
exponential field `(K, E)` satisfying zero-defect Schanuel on ALL `k`-tuples with `k ≤ 2`, together
with a `ℚ`-linearly independent 2-tuple `z₂ : Fin 2 → K` such that
`(z₂, E ∘ z₂) ∈ zeroLocusOver F_decoyB_rat` and **exact `trdeg_ℚ ℚ(z₂, E ∘ z₂) = 2 = n`**. -/
theorem decoyB_unconditional_algClosed_expField_trdeg_two :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (E : K → Kˣ) (z₂ : Fin 2 → K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      (∀ (k : ℕ), k ≤ 2 → ∀ (lam : Fin k → K),
        ExpFieldSchanuelAt (fun x => ((E x : Kˣ) : K)) lam) ∧
      LinearIndependent ℚ z₂ ∧
      pairPoint z₂ (fun i => ((E (z₂ i) : Kˣ) : K)) ∈ zeroLocusOver F_decoyB_rat ∧
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range (pairPoint z₂ (fun i => ((E (z₂ i) : Kˣ) : K))))) =
        ((2 : ℕ) : Cardinal) := by
  obtain ⟨K, i1, i2, i3, _, E, i_K, g, D₀, h0, hadd, hsurj, _, hg_ind, hEv, hy_ind, hD, hpred⟩ :=
    tower_barrier_core 0 36 (by norm_num)
  let ℓ : K := g 0
  let r₀ : K := g 1
  have hE1 : ((E ℓ : Kˣ) : K) = r₀ := by
    simpa [towerY, towerEv, towerXn, ℓ, r₀] using hEv 1
  have hE2 : ((E (r₀ * ℓ) : Kˣ) : K) = 36 := by
    simpa [towerY, towerEv, towerXn, ℓ, r₀] using hEv 2
  let z₂ : Fin 2 → K := ![ℓ, r₀ * ℓ]
  have hz2_comp : z₂ = (towerY i_K g) ∘ Fin.succ := by
    ext j; fin_cases j <;> simp [z₂, towerY, towerXn, ℓ, r₀]
  have hz2_li : LinearIndependent ℚ z₂ := by
    rw [hz2_comp]
    exact hy_ind.comp Fin.succ (Fin.succ_injective 2)
  have hrankD : Module.finrank ℚ D₀ = 3 := by
    rw [hD, finrank_span_eq_card hy_ind, Fintype.card_fin]
  have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
  have hUp2 : PiTower.AsymmetricGelfondAndBarrierLw.SatisfiesSchanuelPredimUpTo K E 2 :=
    PiTower.AsymmetricGelfondAndBarrierLw.satisfiesSchanuelPredimUpTo_of_predim_avoiding_subspace
      E D₀ (by omega) hpred
  have hTuple2 := schanuelTuple_of_predimUpTo h0 hadd hUp2
  let pt := pairPoint z₂ (fun i => ((E (z₂ i) : Kˣ) : K))
  have hmem : pt ∈ zeroLocusOver F_decoyB_rat := by
    intro j
    fin_cases j <;> dsimp only [F_decoyB_rat]
    · simp [pt, z₂, hE1]
    · simp [pt, z₂, hE2]
  have hfree_eq : decoyBFreeCoords pt = g := by
    ext j
    fin_cases j <;> simp [decoyBFreeCoords, pt, z₂, hE1, ℓ, r₀]
  have htr_eq : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range pt)) =
      ((2 : ℕ) : Cardinal) := by
    rw [adjoin_zeroLocusOver_F_decoyB_eq hmem, hfree_eq]
    exact trdeg_adjoin_eq_of_algIndep g hg_ind
  refine ⟨K, i1, i2, i3, E, z₂, h0, hadd, hsurj, ?_, hz2_li, hmem, htr_eq⟩
  intro k hk lam hli
  exact hTuple2 k hk lam hli

/-- Real 2-tuple `[log r, r * log r]` and its complex lift for Decoy B. -/
noncomputable def decoyBRealExponents (r : ℝ) : Fin 2 → ℝ :=
  ![Real.log r, r * Real.log r]

noncomputable def decoyBComplexExponents (r : ℝ) : Fin 2 → ℂ :=
  fun i => ((decoyBRealExponents r i : ℝ) : ℂ)

/-- **Decoy B Real & Complex Root `r_0^{r_0} = 36` (Unconditional Transcendence + `trdeg = 2`):**
Unconditionally on `ℝ` and `ℂ`, there exists a unique real `r₀ > 1` satisfying `r₀ ^ r₀ = 36`, with
`3 < r₀ < 4`, **unconditional `Irrational r₀` and `Transcendental ℚ r₀`** (by coprimality and
Gelfond–Schneider), unconditional `LinearIndependent ℚ (decoyBComplexExponents r₀)`, and
`expGraphPointC (decoyBComplexExponents r₀) ∈ zeroLocus F_decoyB`; moreover, under
`RealSchanuelProp 2`, **exact `trdeg_ℚ ℚ(expGraphPointC (decoyBComplexExponents r₀)) = 2 = n`** is
achieved. -/
theorem decoyB_real_and_complex_trdeg_two :
    ∃! r₀ : ℝ, 1 < r₀ ∧ r₀ ^ r₀ = 36 ∧
      3 < r₀ ∧ r₀ < 4 ∧
      Irrational r₀ ∧
      Transcendental ℚ r₀ ∧
      LinearIndependent ℚ (decoyBComplexExponents r₀) ∧
      expGraphPointC (decoyBComplexExponents r₀) ∈ zeroLocus F_decoyB ∧
      (RealSchanuelProp 2 →
        Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            (Set.range (expGraphPointC (decoyBComplexExponents r₀)))) =
          ((2 : ℕ) : Cardinal)) := by
  obtain ⟨r₀, ⟨hr1, htet2⟩, huniq⟩ :=
    PiTower.MoonshotSuperRootDichotomyAndBounds.existsUnique_superRoot
      (h := 2) (by decide) (by norm_num : (1 : ℝ) < 36)
  have hr_pos : 0 < r₀ := lt_trans zero_lt_one hr1
  have hrpow : r₀ ^ r₀ = 36 := by simpa [PiTower.tetration_two] using htet2
  have hmono2 := PiTower.MoonshotSuperRootDichotomyAndBounds.tetration_strictMonoOn_Ici_one
    2 (by decide)
  have hr3 : 3 < r₀ := by
    by_contra hle3
    push Not at hle3
    have hle27 : PiTower.tetration r₀ 2 ≤ PiTower.tetration 3 2 :=
      hmono2.monotoneOn hr1.le (by norm_num) hle3
    have h3_27 : PiTower.tetration (3 : ℝ) 2 = 27 := by
      rw [PiTower.tetration_two]; norm_num
    linarith
  have hr4 : r₀ < 4 := by
    by_contra hge4
    push Not at hge4
    have hge256 : PiTower.tetration (4 : ℝ) 2 ≤ PiTower.tetration r₀ 2 :=
      hmono2.monotoneOn (by norm_num) hr1.le hge4
    have h4_256 : PiTower.tetration (4 : ℝ) 2 = 256 := by
      rw [PiTower.tetration_two]; norm_num
    linarith
  have hirr : Irrational r₀ := by
    rintro ⟨q, hq_eq⟩
    have hq3 : (3 : ℚ) < q := by exact_mod_cast (hq_eq.symm ▸ hr3 : (3 : ℝ) < q)
    have hq4 : q < 4 := by exact_mod_cast (hq_eq.symm ▸ hr4 : (q : ℝ) < 4)
    have hq_pos : (0 : ℚ) < q := by linarith
    have hnum_pos : (0 : ℤ) < q.num := Rat.num_pos.mpr hq_pos
    let a : ℕ := q.num.toNat
    let b : ℕ := q.den
    have ha_pos : 0 < a := by omega
    have hb_pos : 0 < b := q.pos
    have hb_ge2 : 2 ≤ b := by
      by_contra hb1
      have hb_eq1 : q.den = 1 := by omega
      have hq_int : q = (q.num : ℚ) := by
        have hmul := Rat.mul_den_eq_num q
        rw [hb_eq1, Nat.cast_one, mul_one] at hmul
        exact hmul
      rw [hq_int] at hq3 hq4
      have hm3 : (3 : ℤ) < q.num := by exact_mod_cast hq3
      have hm4 : q.num < 4 := by exact_mod_cast hq4
      omega
    have hcop : Nat.Coprime a b := by
      have h1 : Nat.Coprime q.num.natAbs q.den := q.reduced
      have h2 : q.num.natAbs = a := by
        have := Int.natAbs_of_nonneg hnum_pos.le
        omega
      rwa [h2] at h1
    have hq_cast : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
      rw [Rat.cast_def]
      have : (q.num : ℝ) = (a : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hnum_pos.le).symm
      rw [this]
    have hpow_R : ((a : ℝ) / (b : ℝ)) ^ a = (36 : ℝ) ^ b := by
      have h1 : ((a : ℝ) / (b : ℝ)) ^ ((a : ℝ) / (b : ℝ)) = 36 := by
        rwa [← hq_cast, hq_eq]
      have h2 := congrArg (fun x : ℝ => x ^ b) h1
      have hab_nonneg : 0 ≤ (a : ℝ) / (b : ℝ) := div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)
      rw [← Real.rpow_natCast (((a : ℝ) / (b : ℝ)) ^ ((a : ℝ) / (b : ℝ))) b,
        ← Real.rpow_mul hab_nonneg,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb_pos.ne'), Real.rpow_natCast] at h2
      exact h2
    have hcross_R : (a : ℝ) ^ a = (36 : ℝ) ^ b * (b : ℝ) ^ a := by
      rw [div_pow] at hpow_R
      exact (div_eq_iff (pow_ne_zero a (Nat.cast_ne_zero.mpr hb_pos.ne'))).mp hpow_R
    have hcross_N : a ^ a = 36 ^ b * b ^ a := by exact_mod_cast hcross_R
    have hdvd : b ^ a ∣ a ^ a := ⟨36 ^ b, by rw [hcross_N, mul_comm]⟩
    have hba1 : b ^ a = 1 := by
      have h1 := ((hcop.symm).pow a a).gcd_eq_one
      rwa [Nat.gcd_eq_left hdvd] at h1
    have hba_ge2 : 2 ≤ b ^ a :=
      le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) ha_pos : 2 ≤ 2 ^ a)
        (Nat.pow_le_pow_left hb_ge2 a)
    omega
  have htrans : Transcendental ℚ r₀ := by
    intro halg
    have hgs := PiTower.gelfond_schneider_real r₀ r₀ hr_pos hr1.ne' halg halg hirr
    rw [hrpow] at hgs
    exact hgs (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (36 : ℚ))
  have hlog_ne : Real.log r₀ ≠ 0 := (Real.log_pos hr1).ne'
  have hlin_base : LinearIndependent ℚ ![(1 : ℝ), r₀] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) + (g 1 : ℝ) * r₀ = 0 := by
      simpa [Fin.sum_univ_two, Rat.smul_def] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have h1R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
      apply hirr
      refine ⟨-(g 0 / g 1), ?_⟩
      push_cast; field_simp [h1R]; linarith
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hsum
      exact Rat.cast_eq_zero.mp hsum
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  have hlinR : LinearIndependent ℚ (decoyBRealExponents r₀) := by
    have hmul := PiTower.RealSuperRootBarrier.linearIndependent_mul_right_of_ne_zero
      hlog_ne hlin_base
    convert hmul using 1
    ext i; fin_cases i
    · simp [decoyBRealExponents]
    · rfl
  have hlinC : LinearIndependent ℚ (decoyBComplexExponents r₀) :=
    PiTower.CoupledComplexTowerRank4.linearIndependent_ofReal hlinR
  have hw0 : Complex.exp (decoyBComplexExponents r₀ 0) = (r₀ : ℂ) := by
    change Complex.exp ((Real.log r₀ : ℝ) : ℂ) = (r₀ : ℂ)
    rw [← Complex.ofReal_exp, Real.exp_log hr_pos]
  have hw1 : Complex.exp (decoyBComplexExponents r₀ 1) = 36 := by
    change Complex.exp (((r₀ * Real.log r₀ : ℝ) : ℂ)) = 36
    rw [← Complex.ofReal_exp]
    have hexp : Real.exp (r₀ * Real.log r₀) = r₀ ^ r₀ := by
      rw [Real.rpow_def_of_pos hr_pos, mul_comm]
    rw [hexp, hrpow]
    norm_num
  have hmemC : expGraphPointC (decoyBComplexExponents r₀) ∈ zeroLocus F_decoyB := by
    intro j
    fin_cases j <;> dsimp only [F_decoyB]
    · simp only [map_sub, map_mul, MvPolynomial.eval_X, expGraphPointC_zIdx, expGraphPointC_wIdx]
      rw [hw0]; simp [decoyBComplexExponents, decoyBRealExponents]
    · simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, expGraphPointC_wIdx]
      rw [hw1, sub_self]
  have hmemOver : expGraphPointC (decoyBComplexExponents r₀) ∈ zeroLocusOver F_decoyB_rat := by
    intro j
    fin_cases j <;> dsimp only [F_decoyB_rat]
    · simp only [map_sub, map_mul, MvPolynomial.aeval_X, expGraphPointC_zIdx, expGraphPointC_wIdx]
      rw [hw0]; simp [decoyBComplexExponents, decoyBRealExponents]
    · simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, expGraphPointC_wIdx]
      rw [hw1]; norm_num
  have htr_imp : RealSchanuelProp 2 →
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range (expGraphPointC (decoyBComplexExponents r₀)))) =
        ((2 : ℕ) : Cardinal) := by
    intro hRS2
    have hle2 : Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range (expGraphPointC (decoyBComplexExponents r₀)))) ≤ ((2 : ℕ) : Cardinal) := by
      rw [adjoin_zeroLocusOver_F_decoyB_eq hmemOver]
      exact (PiTower.ExponentialFieldBarrier.trdeg_adjoin_le_card (K := ℚ) (E := ℂ) _).trans
        (Cardinal.mk_range_le.trans (by simp))
    let FR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ
      (Set.range (decoyBRealExponents r₀) ∪ Set.range (Real.exp ∘ decoyBRealExponents r₀))
    let FC : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ
      (Set.range (expGraphPointC (decoyBComplexExponents r₀)))
    have hge2_R : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ ↥FR :=
      hRS2 (decoyBRealExponents r₀) hlinR
    let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
    have hsub : FR ≤ FC.comap ι := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · change ((decoyBRealExponents r₀ i : ℝ) : ℂ) ∈ FC
        exact IntermediateField.subset_adjoin ℚ _ ⟨zIdx i, by simp [decoyBComplexExponents]⟩
      · change ((Real.exp (decoyBRealExponents r₀ i) : ℝ) : ℂ) ∈ FC
        refine IntermediateField.subset_adjoin ℚ _ ⟨wIdx i, ?_⟩
        simp [decoyBComplexExponents, Complex.ofReal_exp]
    let ψ : ↥FR →ₐ[ℚ] ↥FC :=
      { toFun := fun x => ⟨ι x.1, hsub x.2⟩
        map_one' := Subtype.ext ι.map_one
        map_mul' := fun x y => Subtype.ext (ι.map_mul x.1 y.1)
        map_zero' := Subtype.ext ι.map_zero
        map_add' := fun x y => Subtype.ext (ι.map_add x.1 y.1)
        commutes' := fun q => Subtype.ext (ι.commutes q) }
    have hψ_inj : Function.Injective ψ := fun x y hxy =>
      Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val hxy))
    have hge2_C : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ ↥FC :=
      hge2_R.trans (trdeg_le_of_injective ψ hψ_inj)
    exact le_antisymm hle2 hge2_C
  refine ⟨r₀, ⟨hr1, hrpow, hr3, hr4, hirr, htrans, hlinC, hmemC, htr_imp⟩, ?_⟩
  rintro s ⟨hs1, hspow, _⟩
  exact huniq s ⟨hs1, by simpa [PiTower.tetration_two] using hspow⟩

/-! ## Section 4: Grand Unification Packaging Theorem (`round8_zilber_rotundity_dichotomy`) -/

/-- **Round 8 Zilber Exponential-Variety Codimension / Rotundity Dichotomy:**
Packages side-by-side:
1. All four Round 8 Diophantine targets have **codimension-1 overdetermined** (`dim = n - 1 < n`)
   defining varieties with full-rank Jacobians (`6, 4, 4, 4`) and `trdeg_ℚ < n` (`4 < 5` for `^4 π = N`,
   `2 < 3` for `π^π = p/q`, `^4 r = 2`, and `2^(2^√2) = p/q`), so Schanuel refutes all four via
   `schanuel_refutes_nonrotund_generic_solution`.
2. Both `i * π`-omitted positive decoys (`superRoot4 N` at `n = 4, m = 4` and `r_0^{r_0} = 36` at
   `n = 2, m = 2`) have **exact-dimension rotund** (`dim = n`) defining varieties with full-rank
   Jacobians (`4` and `2`), `2n - m = n`, and achieve **exact `trdeg_ℚ = n`** unconditionally in
   algebraically closed exponential fields (and on `ℝ`/`ℂ` under `RealSchanuelProp`). -/
theorem round8_zilber_rotundity_dichotomy :
    -- (I) Four overdetermined codimension-1 non-rotund Round 8 targets (`dim = n - 1 < n`)
    (∀ (N : ℤ) (p : Fin (2 * 5) → ℂ),
      IsOverdeterminedCodimOne 5 (V_tet4 N).expectedDim ∧
      (jacobian (F_tet4 N) p).rank = 6 ∧
      (p ∈ zeroLocus (F_tet4 N) →
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range p)) < ((5 : ℕ) : Cardinal))) ∧
    (∀ (p : ℤ) (q : ℕ), q ≠ 0 → ∀ (pt : Fin (2 * 3) → ℂ),
      IsOverdeterminedCodimOne 3 (V_pipi p q).expectedDim ∧
      (jacobian (F_pipi p q) pt).rank = 4 ∧
      (pt ∈ zeroLocus (F_pipi p q) →
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range pt)) < ((3 : ℕ) : Cardinal))) ∧
    (∀ (a b : ℕ), 0 < b → ∀ (pt : Fin (2 * 3) → ℂ),
      IsOverdeterminedCodimOne 3 (V_tet4_rat a b).expectedDim ∧
      (pt (zIdx (n := 3) 1) ≠ 0 → (jacobian (F_tet4_rat a b) pt).rank = 4) ∧
      (pt ∈ zeroLocus (F_tet4_rat a b) →
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range pt)) < ((3 : ℕ) : Cardinal))) ∧
    (∀ (p : ℤ) (q : ℕ), q ≠ 0 → ∀ (pt : Fin (2 * 3) → ℂ),
      IsOverdeterminedCodimOne 3 (V_twosqrt2 p q).expectedDim ∧
      (pt (zIdx (n := 3) 1) ≠ 0 → (jacobian (F_twosqrt2 p q) pt).rank = 4) ∧
      (pt ∈ zeroLocus (F_twosqrt2 p q) →
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range pt)) < ((3 : ℕ) : Cardinal))) ∧
    -- (II) Two exact-dimension rotund positive decoys (`dim = n`)
    (∀ (N : ℤ), 2 ≤ N →
      IsExactDimensionRotund 4 (V_decoyA N).expectedDim ∧
      (∀ pt : Fin (2 * 4) → ℂ, (jacobian (F_decoyA N) pt).rank = 4) ∧
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
        (E : K → Kˣ) (z₄ : Fin 4 → K),
        LinearIndependent ℚ z₄ ∧
        pairPoint z₄ (fun i => ((E (z₄ i) : Kˣ) : K)) ∈ zeroLocusOver (F_decoyA_rat N) ∧
        Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            (Set.range (pairPoint z₄ (fun i => ((E (z₄ i) : Kˣ) : K))))) =
          ((4 : ℕ) : Cardinal)) ∧
    (IsExactDimensionRotund 2 V_decoyB.expectedDim ∧
      (∀ pt : Fin (2 * 2) → ℂ, (jacobian F_decoyB pt).rank = 2) ∧
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
        (E : K → Kˣ) (z₂ : Fin 2 → K),
        LinearIndependent ℚ z₂ ∧
        pairPoint z₂ (fun i => ((E (z₂ i) : Kˣ) : K)) ∈ zeroLocusOver F_decoyB_rat ∧
        Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            (Set.range (pairPoint z₂ (fun i => ((E (z₂ i) : Kˣ) : K))))) =
          ((2 : ℕ) : Cardinal)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N p
    exact ⟨V_tet4_overdetermined N, (jacobian_F_tet4_rank_eq_six N p).2,
      fun hp => (trdeg_zeroLocus_F_tet4_le_four hp).2.2⟩
  · intro p q hq pt
    exact ⟨V_pipi_overdetermined p q, (jacobian_F_pipi_rank_eq_four p hq pt).2,
      fun hpt => (trdeg_zeroLocus_F_pipi_le_two hq hpt).2.2⟩
  · intro a b hb pt
    exact ⟨V_tet4_rat_overdetermined a b,
      fun hz1 => (jacobian_F_tet4_rat_rank_eq_four a hb hz1).2,
      fun hpt => (trdeg_zeroLocus_F_tet4_rat_le_two a hb hpt).2.2⟩
  · intro p q hq pt
    exact ⟨V_twosqrt2_overdetermined p q,
      fun hz1 => (jacobian_F_twosqrt2_rank_eq_four p hq hz1).2,
      fun hpt => (trdeg_zeroLocus_F_twosqrt2_le_two hq hpt).2.2⟩
  · intro N hN
    obtain ⟨K, i1, i2, i3, E, z₄, _, _, _, _, hli, hmem, htr⟩ :=
      decoyA_unconditional_algClosed_expField_trdeg_four N hN
    exact ⟨(V_decoyA_exact_dimension_rotund N).2,
      fun pt => (jacobian_F_decoyA_rank_eq_four N pt).2.1,
      K, i1, i2, i3, E, z₄, hli, hmem, htr⟩
  · obtain ⟨K, i1, i2, i3, E, z₂, _, _, _, _, hli, hmem, htr⟩ :=
      decoyB_unconditional_algClosed_expField_trdeg_two
    exact ⟨V_decoyB_exact_dimension_rotund.2,
      fun pt => (jacobian_F_decoyB_rank_eq_two pt).2.1,
      K, i1, i2, i3, E, z₂, hli, hmem, htr⟩

end PiTower.Staging.W6A1ZilberRotundity
