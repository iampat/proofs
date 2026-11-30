import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.MoonshotDerivativeObstructionAndKroneckerDrop


/-!
# Moonshot R6.M3c: `(AIL)` ⇒ structural rank (Lock 1C) and Universal Lock 4C on `𝔾_a^{d₀} × 𝔾_m^{d₁}`
(`PiTower.Verified.MoonshotStructuralRankAndUniversalLock4c`)

## Scope (read first)

No round target is proved here. All results are either unconditional statements about abstract
exponential fields `(K, E)` (with `ℚ̄ := algebraicClosure ℚ K`, `ℒ := logSet K E`), statements that
assume `(AIL)` as an explicit hypothesis of an implication, or a conditional reduction that takes
pointwise real Schanuel (`RealSchanuelAt`) as an explicit hypothesis.

1. **Rank via minors (Section 0).** Over fields, `rank` is the largest size of a nonzero square
   minor (`le_rank_of_minor_det_ne_zero`, `exists_minor_det_ne_zero_of_le_rank`), so matrices
   with the same vanishing minors have the same rank (`rank_eq_of_minor_iff`).
2. **`(AIL)` ⇒ structural rank (Section 1).** `SatisfiesStructuralRank K E` (all-representations
   form) and `structuralRank_of_ail`; `exists_log_basis_repr` (unconditional affine representation
   in a `ℚ`-basis of logs) and `exists_algIndep_log_basis_for_matrix` (under `(AIL)`, every matrix
   with entries in `span_{ℚ̄}({1} ∪ ℒ)` obeys structural rank: minor-by-minor equivalence and
   `M.rank = (M_poly over FractionRing).rank`). Over `(ℂ, exp)` this property is a form of Roy's
   structural rank conjecture (brief: "Diaz–Roy"), which the literature records as equivalent to a
   special case of Schanuel's conjecture for logarithms, the case `(AIL)` expresses.
3. **Five/six-exponential corollaries and Lock 1C (Section 2).** `SatisfiesSharpSixExp` (briefed
   name; over `(ℂ, exp)` it is Roy's *strong* six exponentials theorem, see its docstring),
   `SatisfiesStrongSixExp` (homogeneous variant), `SatisfiesStrongFiveExpFull` (Waldschmidt's strong
   five form), the chain `Strong4EFull → SharpSix → StrongSix` and `Strong4EFull → Strong5EFull`,
   the rank-one grid (`rankOne_grid_structural_data`) and
   its `2^{2^{√2}}` instance, and the Lock-1C countermodels for `π_K^{π_K} = N`, `^4 π_K = N`
   (cyclic kernel) and `^4_λ(22/7) = N` in which `AIL`, structural rank, `Strong4EFull`,
   `SharpSix`, `StrongSix` all hold.
4. **Universal Lock 4C (Section 3).** For all `d₀ d₁ m l`, `ℚ̄`-tangent maps `A`, `B` (Rule A1 by
   typing) and lattice vectors `Γ` obeying Rule A2: entries of `evalLogMat A B Γ` lie in
   `span_{ℚ̄}({1} ∪ ℒ)` (immediate from Rule A2), the matrix obeys structural rank under `(AIL)`,
   and injective `A.mulVec` plus Hermite–Lindemann forces every multiplicative exponent to be `0`.
   `SatisfiesUniversalLock4C` holds under `(AIL)`, hence in all three Lock-1 countermodels
   (`universal_lock4c_holds_in_lock1_models`); its injective part holds on `(ℂ, exp)`.
5. **Escape and O3 (Section 4).** `nonAlgTangent_gm3_escapes_lock1` (conditional on
   `RealSchanuelAt`): the relevant tangent directions on `𝔾_m³` have a transcendental coordinate,
   so they violate Rule A1. O3 witnesses `o3_non_injective_A_allows_nonzero_mult` and
   `o3_structuralRank_fails_without_ail`.

## Not delivered

* The Lock-1C model theorems list `Strong4EFull`, `SharpSix`, `StrongSix` but not
  `Strong5EFull` (which follows from `Strong4EFull` by `strongFiveExpFull_of_strongFourExpFull`).
* Refutation of the existence form `MatrixObeysStructuralRank` without `(AIL)`: the O3 witness
  refutes only the all-representations form `SatisfiesStructuralRank`.
* The briefed `𝔾_m²` escape: the honest geometry uses three exponentials (`𝔾_m³`).
-/

namespace PiTower.MoonshotStructuralRankAndUniversalLock4c

open Matrix
open PiTower.FrozenRound4 PiTower.BarrierModelsSatisfyAil PiTower.MoonshotFourExpAndTowerReductions
  PiTower.BarrierSchanuelDefectAndEulerGs

section S0_RankViaMinors

/-- A nonzero `s × s` minor (rows `row`, columns `col`, arbitrary maps) forces `s ≤ rank`. -/
theorem le_rank_of_minor_det_ne_zero {F : Type*} [Field F] {d l s : ℕ}
    (A : Matrix (Fin d) (Fin l) F) (row : Fin s → Fin d) (col : Fin s → Fin l)
    (h : (A.submatrix row col).det ≠ 0) : s ≤ A.rank := by
  have h1 := Matrix.rank_of_det_ne_zero h
  rw [Fintype.card_fin] at h1
  rw [← h1]
  exact Matrix.rank_submatrix_le A row col

/-- Over a field, every `s ≤ rank A` is realized by a nonzero `s × s` minor (independent rows,
then independent columns of the selected rows). -/
theorem exists_minor_det_ne_zero_of_le_rank {F : Type*} [Field F] {d l s : ℕ}
    (A : Matrix (Fin d) (Fin l) F) (hs : s ≤ A.rank) :
    ∃ (row : Fin s → Fin d) (col : Fin s → Fin l), (A.submatrix row col).det ≠ 0 := by
  classical
  rw [Matrix.rank_eq_finrank_span_row] at hs
  obtain ⟨f, hfmem, -, hfli⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range A.row)
  choose ri hri using hfmem
  let row : Fin s → Fin d := fun i => ri (Fin.castLE hs i)
  let A' : Matrix (Fin s) (Fin l) F := A.submatrix row id
  have hA'li : LinearIndependent F A'.row := by
    have : A'.row = f ∘ Fin.castLE hs := by
      funext i
      change A.row (ri (Fin.castLE hs i)) = f (Fin.castLE hs i)
      exact hri _
    rw [this]
    exact hfli.comp _ (Fin.castLE_injective hs)
  have hA'rank : A'.rank = s := by
    rw [hA'li.rank_matrix, Fintype.card_fin]
  have hs2 : s ≤ Module.finrank F (Submodule.span F (Set.range A'ᵀ.row)) := by
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_transpose, hA'rank]
  obtain ⟨g, hgmem, -, hgli⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range A'ᵀ.row)
  choose ci hci using hgmem
  let col : Fin s → Fin l := fun j => ci (Fin.castLE hs2 j)
  refine ⟨row, col, ?_⟩
  have hBli : LinearIndependent F (A.submatrix row col)ᵀ.row := by
    have : (A.submatrix row col)ᵀ.row = g ∘ Fin.castLE hs2 := by
      funext j
      change A'ᵀ.row (ci (Fin.castLE hs2 j)) = g (Fin.castLE hs2 j)
      exact hci _
    rw [this]
    exact hgli.comp _ (Fin.castLE_injective hs2)
  have hunit : IsUnit (A.submatrix row col)ᵀ := linearIndependent_row_iff_isUnit.mp hBli
  have hdet : IsUnit (A.submatrix row col)ᵀ.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.det_transpose] at hdet
  exact hdet.ne_zero

/-- **Rank via minors.** Two matrices of the same shape, over possibly different fields, with the
same vanishing pattern of all square minors have the same rank. -/
theorem rank_eq_of_minor_iff {F F' : Type*} [Field F] [Field F'] {d l : ℕ}
    (A : Matrix (Fin d) (Fin l) F) (B : Matrix (Fin d) (Fin l) F')
    (h : ∀ (s : ℕ) (row : Fin s → Fin d) (col : Fin s → Fin l),
      (A.submatrix row col).det = 0 ↔ (B.submatrix row col).det = 0) :
    A.rank = B.rank := by
  apply le_antisymm
  · obtain ⟨row, col, hne⟩ := exists_minor_det_ne_zero_of_le_rank A le_rfl
    exact le_rank_of_minor_det_ne_zero B row col (fun h0 => hne ((h _ row col).mpr h0))
  · obtain ⟨row, col, hne⟩ := exists_minor_det_ne_zero_of_le_rank B le_rfl
    exact le_rank_of_minor_det_ne_zero A row col (fun h0 => hne ((h _ row col).mp h0))

/-- Minors commute with an injective ring hom: a minor of `P.map f` vanishes iff the same minor of
`P` vanishes. -/
theorem det_submatrix_map_eq_zero_iff {R S : Type*} [CommRing R] [CommRing S] {d l s : ℕ}
    (f : R →+* S) (hf : Function.Injective f) (P : Matrix (Fin d) (Fin l) R)
    (row : Fin s → Fin d) (col : Fin s → Fin l) :
    ((P.map f).submatrix row col).det = 0 ↔ (P.submatrix row col).det = 0 := by
  rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact map_eq_zero_iff f hf

/-- If `φ : k[X₀,…,X_{r-1}] →+* K` is injective, then `P.map φ` and `P` have the same vanishing
minors, and `rank (P.map φ)` over `K` equals the rank of `P` over the fraction field. -/
theorem minor_iff_and_rank_eq_of_injective {k K : Type*} [Field k] [Field K] {r d l : ℕ}
    (φ : MvPolynomial (Fin r) k →+* K) (hφ : Function.Injective φ)
    (P : Matrix (Fin d) (Fin l) (MvPolynomial (Fin r) k)) :
    (∀ (s : ℕ) (row : Fin s → Fin d) (col : Fin s → Fin l),
      ((P.map φ).submatrix row col).det = 0 ↔ (P.submatrix row col).det = 0) ∧
    (P.map φ).rank =
      (P.map (algebraMap (MvPolynomial (Fin r) k) (FractionRing (MvPolynomial (Fin r) k)))).rank := by
  have hinj : Function.Injective
      (algebraMap (MvPolynomial (Fin r) k) (FractionRing (MvPolynomial (Fin r) k))) :=
    IsFractionRing.injective _ _
  refine ⟨fun s row col => det_submatrix_map_eq_zero_iff φ hφ P row col, ?_⟩
  refine rank_eq_of_minor_iff _ _ fun s row col => ?_
  rw [det_submatrix_map_eq_zero_iff φ hφ P row col,
    det_submatrix_map_eq_zero_iff _ hinj P row col]

end S0_RankViaMinors

section S1_StructuralRank

/-- The affine polynomial matrix `M_poly i j = C (c i j) + ∑ k, C (a i j k) * X k`. -/
noncomputable def affinePolyMat {F : Type*} [CommRing F] {d l r : ℕ}
    (c : Matrix (Fin d) (Fin l) F) (a : Fin d → Fin l → Fin r → F) :
    Matrix (Fin d) (Fin l) (MvPolynomial (Fin r) F) :=
  Matrix.of fun i j => affineMvPoly (c i j) (a i j)

/-- Entry formula for `affinePolyMat` (definitional). -/
theorem affinePolyMat_apply {F : Type*} [CommRing F] {d l r : ℕ}
    (c : Matrix (Fin d) (Fin l) F) (a : Fin d → Fin l → Fin r → F) (i : Fin d) (j : Fin l) :
    affinePolyMat c a i j =
      MvPolynomial.C (c i j) + ∑ k : Fin r, MvPolynomial.C (a i j k) * MvPolynomial.X k :=
  rfl

/-- Evaluating `affinePolyMat c a` at `u` gives `c i j + ∑ k, a i j k * u k`. -/
theorem aeval_affinePolyMat {K : Type} [Field K] [CharZero K] {d l r : ℕ}
    (u : Fin r → K) (c : Matrix (Fin d) (Fin l) ↥(algebraicClosure ℚ K))
    (a : Fin d → Fin l → Fin r → ↥(algebraicClosure ℚ K)) (i : Fin d) (j : Fin l) :
    MvPolynomial.aeval u (affinePolyMat c a i j) = (c i j : K) + ∑ k : Fin r, (a i j k : K) * u k := by
  simp only [affinePolyMat_apply, map_add, map_sum, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X]
  rfl

/-- **Structural rank property** (all-representations form) in `(K, E)`: for every `ℚ`-linearly
independent tuple `u` of logarithms of algebraic numbers and every affine `ℚ̄`-coefficient
matrix `M_poly` in the indeterminates `X_k ↦ u k`, the evaluated matrix `M_poly(u)` has exactly
the same vanishing minors as `M_poly`, and its rank over `K` equals the rank of `M_poly` over
`FractionRing (MvPolynomial (Fin r) ℚ̄)`. Over `(ℂ, exp)` this is Roy's structural rank
conjecture (named Diaz–Roy in the brief) in a form for matrices with entries in
`span_{ℚ̄}({1} ∪ ℒ)`, strengthened by the minor-by-minor equivalence. -/
def SatisfiesStructuralRank (K : Type) [Field K] [CharZero K] (E : K → Kˣ) : Prop :=
  ∀ (d l r : ℕ) (u : Fin r → K), LinearIndependent ℚ u → (∀ k, u k ∈ logSet K E) →
    ∀ (c : Matrix (Fin d) (Fin l) ↥(algebraicClosure ℚ K))
      (a : Fin d → Fin l → Fin r → ↥(algebraicClosure ℚ K)),
      (∀ (s : ℕ) (row : Fin s → Fin d) (col : Fin s → Fin l),
        (((affinePolyMat c a).map (MvPolynomial.aeval u)).submatrix row col).det = 0 ↔
          ((affinePolyMat c a).submatrix row col).det = 0) ∧
      ((affinePolyMat c a).map (MvPolynomial.aeval u)).rank =
        ((affinePolyMat c a).map
          (algebraMap (MvPolynomial (Fin r) ↥(algebraicClosure ℚ K))
            (FractionRing (MvPolynomial (Fin r) ↥(algebraicClosure ℚ K))))).rank

/-- **`(AIL) ⇒ structural rank`.** `AIL` makes `aeval u` injective on `MvPolynomial (Fin r) ℚ̄`, so
minors and rank are preserved. No homomorphism hypotheses on `E` are needed. -/
theorem structuralRank_of_ail {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    (hAIL : SatisfiesAIL K E) : SatisfiesStructuralRank K E := by
  intro d l r u hli hlog c a
  have hQ : AlgebraicIndependent ℚ u := hAIL u hli hlog
  have hQb : AlgebraicIndependent ↥(algebraicClosure ℚ K) u := hQ.extendScalars _
  exact minor_iff_and_rank_eq_of_injective (MvPolynomial.aeval u).toRingHom hQb _

/-- Any finite family in `span_{ℚ̄}({1} ∪ ℒ)` is affine over `ℚ̄` in a single `ℚ`-linearly
independent tuple `u` of logarithms of algebraic numbers (unconditional; uses only that `E` is a
homomorphism). -/
theorem exists_log_basis_repr {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {ι : Type} [Fintype ι] (z : ι → K) (hz : ∀ i, z i ∈ qbarSpanLogs K E) :
    ∃ (r : ℕ) (u : Fin r → K), LinearIndependent ℚ u ∧ (∀ k, u k ∈ logSet K E) ∧
      ∃ (c : ι → ↥(algebraicClosure ℚ K)) (a : ι → Fin r → ↥(algebraicClosure ℚ K)),
        ∀ i, z i = (c i : K) + ∑ k : Fin r, (a i k : K) * u k := by
  classical
  let Qb := algebraicClosure ℚ K
  have hfin : ∀ i, ∃ s : Finset K, (∀ w ∈ s, w ∈ logSet K E) ∧
      z i ∈ Submodule.span ↥Qb (insert (1 : K) (s : Set K)) := by
    intro i
    obtain ⟨t, ht_sub, hmem⟩ := Submodule.mem_span_finite_of_mem_span (hz i)
    let s : Finset K := t.filter (fun w => w ∈ logSet K E)
    refine ⟨s, fun w hw => (Finset.mem_filter.mp hw).2, ?_⟩
    refine Submodule.span_mono ?_ hmem
    intro w hw
    have hwt := ht_sub hw
    rcases Set.mem_insert_iff.mp hwt with rfl | hwlog
    · exact Set.mem_insert 1 _
    · exact Set.mem_insert_of_mem 1 (Finset.mem_filter.mpr ⟨hw, hwlog⟩)
  choose sf hsf_log hsf_mem using hfin
  let S : Finset K := Finset.univ.biUnion sf
  have hS_log : ∀ w ∈ (S : Set K), IsAlgebraic ℚ ((E w : Kˣ) : K) := by
    intro w hw
    obtain ⟨i, -, hwi⟩ := Finset.mem_biUnion.mp hw
    exact hsf_log i w hwi
  let W : Submodule ℚ K := Submodule.span ℚ (S : Set K)
  have : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ S.finite_toSet
  let b := Module.finBasis ℚ W
  let r : ℕ := Module.finrank ℚ W
  let u : Fin r → K := fun k => (b k : K)
  have hu_li : LinearIndependent ℚ u := b.linearIndependent.map' W.subtype W.ker_subtype
  have hu_log : ∀ k : Fin r, u k ∈ logSet K E := fun k =>
    isAlgebraic_E_of_mem_span h0 hadd hS_log (b k).2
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
  have hrepr_all : ∀ i, ∃ (c0 : ↥Qb) (a0 : Fin r → ↥Qb),
      z i = (c0 : K) + ∑ k : Fin r, (a0 k : K) * u k := by
    intro i
    have hsf_le : (sf i : Set K) ⊆ (S : Set K) := fun w hw =>
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hw⟩
    have hmem_u : z i ∈ Submodule.span ↥Qb (insert (1 : K) (Set.range u)) := by
      have hstep1 : z i ∈ Submodule.span ↥Qb (insert (1 : K) (S : Set K)) :=
        Submodule.span_mono (Set.insert_subset_insert hsf_le) (hsf_mem i)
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
  choose c a hca using hrepr_all
  exact ⟨r, u, hu_li, hu_log, c, a, hca⟩

/-- A matrix `M` over `K` **obeys structural rank** if it is the evaluation `M_poly(u)` of an affine
`ℚ̄`-polynomial matrix at an algebraically independent (over `ℚ̄`) `ℚ`-basis tuple `u` of logs,
with the minor-by-minor equivalence and the rank equality. -/
def MatrixObeysStructuralRank (K : Type) [Field K] [CharZero K] (E : K → Kˣ) {d l : ℕ}
    (M : Matrix (Fin d) (Fin l) K) : Prop :=
  ∃ (r : ℕ) (u : Fin r → K), LinearIndependent ℚ u ∧ (∀ k, u k ∈ logSet K E) ∧
    AlgebraicIndependent ↥(algebraicClosure ℚ K) u ∧
    ∃ (c : Matrix (Fin d) (Fin l) ↥(algebraicClosure ℚ K))
      (a : Fin d → Fin l → Fin r → ↥(algebraicClosure ℚ K)),
      (∀ i j, MvPolynomial.aeval u (affinePolyMat c a i j) = M i j) ∧
      (∀ (s : ℕ) (row : Fin s → Fin d) (col : Fin s → Fin l),
        (M.submatrix row col).det = 0 ↔ ((affinePolyMat c a).submatrix row col).det = 0) ∧
      M.rank =
        ((affinePolyMat c a).map
          (algebraMap (MvPolynomial (Fin r) ↥(algebraicClosure ℚ K))
            (FractionRing (MvPolynomial (Fin r) ↥(algebraicClosure ℚ K))))).rank

/-- **Section 1 headline.** Under `(AIL)`, every matrix with entries in `span_{ℚ̄}({1} ∪ ℒ)` obeys
structural rank (existence of the representation, algebraic independence, minor equivalence,
rank equality). -/
theorem exists_algIndep_log_basis_for_matrix {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b) (hAIL : SatisfiesAIL K E)
    {d l : ℕ} (M : Matrix (Fin d) (Fin l) K) (hM : ∀ i j, M i j ∈ qbarSpanLogs K E) :
    MatrixObeysStructuralRank K E M := by
  obtain ⟨r, u, hli, hlog, c, a, hca⟩ :=
    exists_log_basis_repr h0 hadd (fun p : Fin d × Fin l => M p.1 p.2) (fun p => hM p.1 p.2)
  let c' : Matrix (Fin d) (Fin l) ↥(algebraicClosure ℚ K) := Matrix.of fun i j => c (i, j)
  let a' : Fin d → Fin l → Fin r → ↥(algebraicClosure ℚ K) := fun i j => a (i, j)
  have heval : ∀ i j, MvPolynomial.aeval u (affinePolyMat c' a' i j) = M i j := by
    intro i j
    rw [aeval_affinePolyMat]
    exact (hca (i, j)).symm
  have hMeq : M = (affinePolyMat c' a').map (MvPolynomial.aeval u) := by
    ext i j
    exact (heval i j).symm
  obtain ⟨hminor, hrank⟩ := structuralRank_of_ail hAIL d l r u hli hlog c' a'
  refine ⟨r, u, hli, hlog, (hAIL u hli hlog).extendScalars _, c', a', heval, ?_, ?_⟩
  · intro s row col
    rw [hMeq]
    exact hminor s row col
  · rw [hMeq]
    exact hrank

end S1_StructuralRank

section S2_SixExpAndLock1C

/-- Six-exponential property under the briefed name: for `ℚ̄`-independent `x : Fin 2 → K` and
`y : Fin 3 → K`, some `x i * y j ∉ span_{ℚ̄}({1} ∪ ℒ)`. Over `(ℂ, exp)` this is Roy's **strong** six
exponentials theorem (Roy 1992, Sect. 4, Cor. 2, as cited by Wikipedia "Six exponentials theorem",
read 2026-11-29). The literature's *sharp* six exponentials theorem (Waldschmidt 2005, Thm 1.4) is
the `β`-shift form with `ℚ`-independence; the briefed name does not match the literature. -/
def SatisfiesSharpSixExp (K : Type) [Field K] [CharZero K] (E : K → Kˣ) : Prop :=
  ∀ (x : Fin 2 → K) (y : Fin 3 → K),
    LinearIndependent ↥(algebraicClosure ℚ K) x →
    LinearIndependent ↥(algebraicClosure ℚ K) y →
    ∃ (i : Fin 2) (j : Fin 3), x i * y j ∉ qbarSpanLogs K E

/-- Homogeneous six-exponential property under the briefed name: as `SatisfiesSharpSixExp` with
`span_{ℚ̄}(ℒ)` (no `1`) in place of `span_{ℚ̄}({1} ∪ ℒ)`; formally weaker. -/
def SatisfiesStrongSixExp (K : Type) [Field K] [CharZero K] (E : K → Kˣ) : Prop :=
  ∀ (x : Fin 2 → K) (y : Fin 3 → K),
    LinearIndependent ↥(algebraicClosure ℚ K) x →
    LinearIndependent ↥(algebraicClosure ℚ K) y →
    ∃ (i : Fin 2) (j : Fin 3), x i * y j ∉ Submodule.span ↥(algebraicClosure ℚ K) (logSet K E)

/-- `Strong4EFull ⇒ SharpSix`: restrict `y` to its first two coordinates. -/
theorem sharpSixExp_of_strongFourExpFull {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    (h : SatisfiesStrongFourExpFull K E) : SatisfiesSharpSixExp K E := by
  intro x y hx hy
  obtain ⟨i, j, hij⟩ := h x (fun j => y (Fin.castSucc j)) hx (hy.comp _ (Fin.castSucc_injective 2))
  exact ⟨i, Fin.castSucc j, hij⟩

/-- `SharpSix ⇒ StrongSix`: span monotonicity. -/
theorem strongSixExp_of_sharpSixExp {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    (h : SatisfiesSharpSixExp K E) : SatisfiesStrongSixExp K E := by
  intro x y hx hy
  obtain ⟨i, j, hij⟩ := h x y hx hy
  exact ⟨i, j, fun hmem => hij (Submodule.span_mono (Set.subset_insert _ _) hmem)⟩

/-- The implication chain `Strong4EFull → SharpSix ∧ StrongSix`. -/
theorem strongFourExpFull_imp_sharpSix_imp_strongSix {K : Type} [Field K] [CharZero K]
    {E : K → Kˣ} :
    SatisfiesStrongFourExpFull K E → SatisfiesSharpSixExp K E ∧ SatisfiesStrongSixExp K E :=
  fun h => ⟨sharpSixExp_of_strongFourExpFull h,
    strongSixExp_of_sharpSixExp (sharpSixExp_of_strongFourExpFull h)⟩

/-- **Strong five exponentials property** (Waldschmidt's strong five exponentials conjecture over
`(ℂ, exp)`, as stated by Wikipedia "Six exponentials theorem", read 2026-11-29): for `ℚ̄`-independent
pairs `x, y`, one of `x₀y₀, x₀y₁, x₁y₀, x₁y₁, x₀/x₁` lies outside `span_{ℚ̄}({1} ∪ ℒ)`. -/
def SatisfiesStrongFiveExpFull (K : Type) [Field K] [CharZero K] (E : K → Kˣ) : Prop :=
  ∀ (x y : Fin 2 → K),
    LinearIndependent ↥(algebraicClosure ℚ K) x →
    LinearIndependent ↥(algebraicClosure ℚ K) y →
    (∃ (i j : Fin 2), x i * y j ∉ qbarSpanLogs K E) ∨ x 0 / x 1 ∉ qbarSpanLogs K E

/-- `Strong4EFull ⇒ Strong5EFull` (the first disjunct already holds). -/
theorem strongFiveExpFull_of_strongFourExpFull {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    (h : SatisfiesStrongFourExpFull K E) : SatisfiesStrongFiveExpFull K E :=
  fun x y hx hy => Or.inl (h x y hx hy)

/-- `(AIL) ⇒ Strong5EFull` in algebraically closed characteristic-zero exponential fields. -/
theorem strongFiveExpFull_of_ail {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {E : K → Kˣ}
    (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b) (hAIL : SatisfiesAIL K E) :
    SatisfiesStrongFiveExpFull K E :=
  strongFiveExpFull_of_strongFourExpFull (strongFourExpFull_of_ail h0 hadd hAIL)

/-- In any algebraically closed characteristic-zero exponential field, `(AIL)` gives structural
rank, `Strong4EFull`, `SharpSix` and `StrongSix` simultaneously. -/
theorem lock1c_suite_of_ail {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {E : K → Kˣ}
    (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b) (hAIL : SatisfiesAIL K E) :
    SatisfiesStructuralRank K E ∧ SatisfiesStrongFourExpFull K E ∧
      SatisfiesSharpSixExp K E ∧ SatisfiesStrongSixExp K E := by
  have h4 := strongFourExpFull_of_ail h0 hadd hAIL
  exact ⟨structuralRank_of_ail hAIL, h4, strongFourExpFull_imp_sharpSix_imp_strongSix h4⟩

/-! ### The rank-one `2 × 2` grid -/

/-- Coefficients of the rank-one lift `!![X₀, β X₀; X₁, β X₁]`. -/
def rankOneCoeff {F : Type*} [CommRing F] (β : F) : Fin 2 → Fin 2 → Fin 2 → F :=
  fun i j k => (if k = i then 1 else 0) * ![1, β] j

/-- The rank-one lift equals `vecMulVec (X₀, X₁) (1, β)`. -/
theorem affinePolyMat_rankOne {F : Type*} [CommRing F] (β : F) :
    affinePolyMat (0 : Matrix (Fin 2) (Fin 2) F) (rankOneCoeff β) =
      Matrix.vecMulVec (fun i => MvPolynomial.X i) (fun j => MvPolynomial.C (![1, β] j)) := by
  ext1 i j
  simp only [affinePolyMat_apply, rankOneCoeff, Matrix.zero_apply, map_zero, zero_add,
    Matrix.vecMulVec_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    ring
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- `vecMulVec` commutes with entrywise ring homs. -/
theorem vecMulVec_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m n : Type*}
    (v : m → R) (w : n → R) :
    (Matrix.vecMulVec v w).map f = Matrix.vecMulVec (fun i => f (v i)) (fun j => f (w j)) := by
  ext i j
  simp [Matrix.vecMulVec_apply]

/-- A `vecMulVec v w` with a nonzero `v i₀` and a nonzero `w j₀` has rank exactly `1`. -/
theorem rank_vecMulVec_eq_one {F : Type*} [Field F] {d l : ℕ} (v : Fin d → F) (w : Fin l → F)
    (i₀ : Fin d) (j₀ : Fin l) (hv : v i₀ ≠ 0) (hw : w j₀ ≠ 0) :
    (Matrix.vecMulVec v w).rank = 1 := by
  apply le_antisymm (Matrix.rank_vecMulVec_le v w)
  apply le_rank_of_minor_det_ne_zero _ (fun _ : Fin 1 => i₀) (fun _ => j₀)
  rw [Matrix.det_unique]
  simpa [Matrix.vecMulVec_apply] using mul_ne_zero hv hw

/-- The symbolic lift of the rank-one grid has identically vanishing determinant. -/
theorem affinePolyMat_rankOne_det {F : Type*} [CommRing F] (β : F) :
    (affinePolyMat (0 : Matrix (Fin 2) (Fin 2) F) (rankOneCoeff β)).det = 0 := by
  rw [affinePolyMat_rankOne, Matrix.det_fin_two]
  simp only [Matrix.vecMulVec_apply]
  ring

/-- **Rank-one grids carry no structural-rank contradiction.** For logs `ℓ₀ ≠ 0, ℓ₁` and `β ∈ ℚ̄`,
`M = !![ℓ₀, β ℓ₀; ℓ₁, β ℓ₁]` has entries in `span_{ℚ̄}({1} ∪ ℒ)`, is the evaluation of
`!![X₀, β X₀; X₁, β X₁]`, whose determinant is `0`, and both have rank `1`. Holds in every `(K, E)`. -/
theorem rankOne_grid_structural_data {K : Type} [Field K] [CharZero K] (E : K → Kˣ)
    (ℓ : Fin 2 → K) (hℓ : ∀ k, ℓ k ∈ logSet K E) (hℓ0 : ℓ 0 ≠ 0)
    (β : ↥(algebraicClosure ℚ K)) :
    (∀ i j, Matrix.vecMulVec ℓ ![(1 : K), (β : K)] i j ∈ qbarSpanLogs K E) ∧
    (affinePolyMat (0 : Matrix (Fin 2) (Fin 2) ↥(algebraicClosure ℚ K))
        (rankOneCoeff β)).map (MvPolynomial.aeval ℓ) =
      Matrix.vecMulVec ℓ ![(1 : K), (β : K)] ∧
    (affinePolyMat (0 : Matrix (Fin 2) (Fin 2) ↥(algebraicClosure ℚ K)) (rankOneCoeff β)).det = 0 ∧
    (Matrix.vecMulVec ℓ ![(1 : K), (β : K)]).rank = 1 ∧
    ((affinePolyMat (0 : Matrix (Fin 2) (Fin 2) ↥(algebraicClosure ℚ K)) (rankOneCoeff β)).map
      (algebraMap (MvPolynomial (Fin 2) ↥(algebraicClosure ℚ K))
        (FractionRing (MvPolynomial (Fin 2) ↥(algebraicClosure ℚ K))))).rank = 1 := by
  refine ⟨?_, ?_, affinePolyMat_rankOne_det β, ?_, ?_⟩
  · intro i j
    have hl : ℓ i ∈ qbarSpanLogs K E := Submodule.subset_span (Set.mem_insert_of_mem _ (hℓ i))
    fin_cases j
    · simpa [Matrix.vecMulVec_apply] using hl
    · have := Submodule.smul_mem (qbarSpanLogs K E) β hl
      simpa [Matrix.vecMulVec_apply, Algebra.smul_def, mul_comm] using this
  · rw [affinePolyMat_rankOne]
    ext i j
    fin_cases j <;> simp [Matrix.vecMulVec_apply]
  · exact rank_vecMulVec_eq_one _ _ 0 0 hℓ0 (by simp)
  · rw [affinePolyMat_rankOne, vecMulVec_map]
    have hinj : Function.Injective
        (algebraMap (MvPolynomial (Fin 2) ↥(algebraicClosure ℚ K))
          (FractionRing (MvPolynomial (Fin 2) ↥(algebraicClosure ℚ K)))) :=
      IsFractionRing.injective _ _
    refine rank_vecMulVec_eq_one _ _ 0 0 ?_ ?_
    · exact (map_ne_zero_iff _ hinj).mpr (MvPolynomial.X_ne_zero _)
    · simp

end S2_SixExpAndLock1C

section S2b_TwoTowerInstanceAndLock1C

open PiTower.MoonshotDerivativeObstructionAndKroneckerDrop in
/-- **Instance `2^{2^{√2}}`.** Under the hypothesis that `2^{2^{√2}}` is algebraic (the briefed case
`2^{2^{√2}} = p/q` included), the grid `!![log 2, √2 log 2; 2^{√2} log 2, √2 2^{√2} log 2]` is a
rank-one structural-rank datum: `u = (log 2, 2^{√2} log 2)` is a `ℚ`-independent pair of logs,
the lift has determinant `0`, and both ranks are `1`. So the structural rank property yields no
contradiction with the hypothesis on this grid. -/
theorem two_tower_grid_no_structural_contradiction
    (h : IsAlgebraic ℚ ((((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) : ℝ) : ℂ)) :
    let ℓ : Fin 2 → ℂ :=
      ![(Real.log 2 : ℂ), (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) * (Real.log 2 : ℂ)]
    let β : ↥(algebraicClosure ℚ ℂ) :=
      ⟨(Real.sqrt 2 : ℂ), mem_algebraicClosure_iff.mpr isAlgebraic_sqrt_two_complex⟩
    LinearIndependent ℚ ℓ ∧ (∀ k, ℓ k ∈ logSet ℂ complexExpUnit) ∧
    (∀ i j, Matrix.vecMulVec ℓ ![(1 : ℂ), (β : ℂ)] i j ∈ qbarSpanLogs ℂ complexExpUnit) ∧
    (affinePolyMat (0 : Matrix (Fin 2) (Fin 2) ↥(algebraicClosure ℚ ℂ))
        (rankOneCoeff β)).map (MvPolynomial.aeval ℓ) =
      Matrix.vecMulVec ℓ ![(1 : ℂ), (β : ℂ)] ∧
    (affinePolyMat (0 : Matrix (Fin 2) (Fin 2) ↥(algebraicClosure ℚ ℂ)) (rankOneCoeff β)).det = 0 ∧
    (Matrix.vecMulVec ℓ ![(1 : ℂ), (β : ℂ)]).rank = 1 ∧
    ((affinePolyMat (0 : Matrix (Fin 2) (Fin 2) ↥(algebraicClosure ℚ ℂ)) (rankOneCoeff β)).map
      (algebraMap (MvPolynomial (Fin 2) ↥(algebraicClosure ℚ ℂ))
        (FractionRing (MvPolynomial (Fin 2) ↥(algebraicClosure ℚ ℂ))))).rank = 1 := by
  intro ℓ β
  have hlog2 : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
  have hlog : ∀ k, ℓ k ∈ logSet ℂ complexExpUnit := by
    intro k
    fin_cases k
    · change IsAlgebraic ℚ (Complex.exp (Real.log 2 : ℂ))
      rw [← Complex.ofReal_exp, Real.exp_log two_pos]
      simpa using isAlgebraic_complex_nat 2
    · change IsAlgebraic ℚ (Complex.exp ((((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) * (Real.log 2 : ℂ)))
      rw [exp_two_rpow_sqrt_two_mul_log_two]
      exact h
  have hli : LinearIndependent ℚ ℓ := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    simp only [Rat.smul_def] at hst
    have h1 : ((s : ℂ) + (t : ℂ) * (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)) * (Real.log 2 : ℂ) = 0 := by
      linear_combination hst
    have h2 := (mul_eq_zero.mp h1).resolve_right hlog2
    by_cases ht : t = 0
    · subst ht
      simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h2
      exact ⟨h2, rfl⟩
    · exfalso
      have htC : (t : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr ht
      have heq : (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) = (((-s / t : ℚ)) : ℂ) := by
        push_cast
        field_simp
        linear_combination h2
      apply transcendental_two_rpow_sqrt_two_C
      rw [heq]
      simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-s / t)
  obtain ⟨hmem, hmap, hdet, hrank, hrankF⟩ :=
    rankOne_grid_structural_data complexExpUnit ℓ hlog (by simpa [ℓ] using hlog2) β
  exact ⟨hli, hlog, hmem, hmap, hdet, hrank, hrankF⟩

/-- **Lock 1C for `π_K ^ π_K = N`**: a countable algebraically closed exponential field with
`π_K^{π_K} = N` satisfying `AIL`, structural rank, `Strong4EFull`, `SharpSix`, `StrongSix`. -/
theorem lock1c_structuralRank_insufficient_for_tet2_pi (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      i_K ^ (2 : ℕ) = -1 ∧ ((E (i_K * π_K) : Kˣ) : K) = -1 ∧ Transcendental ℚ π_K ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = (N : K) ∧
      SatisfiesAIL K E ∧ SatisfiesStructuralRank K E ∧ SatisfiesStrongFourExpFull K E ∧
      SatisfiesSharpSixExp K E ∧ SatisfiesStrongSixExp K E := by
  obtain ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, h0, hadd, -, hi, hEiπ, hπ, hEℓ, htop, -, -, -, -,
    -, -, hAIL, -, -, -⟩ := lock1_strongFourExp_insufficient_for_tet2_pi N hN
  obtain ⟨hSR, h4F, hSh, hSt⟩ := lock1c_suite_of_ail h0 hadd hAIL
  exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, h0, hadd, hi, hEiπ, hπ, hEℓ, htop, hAIL, hSR, h4F,
    hSh, hSt⟩

/-- **Lock 1C for `^4 π_K = N`** with standard cyclic kernel `2 i_K π_K ℤ`. -/
theorem lock1c_structuralRank_insufficient_for_tet4_pi (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧ ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
      (∀ x : K, E x = 1 ↔ ∃ k : ℤ, x = (k : K) * (2 * i_K * π_K)) ∧
      SatisfiesAIL K E ∧ SatisfiesStructuralRank K E ∧ SatisfiesStrongFourExpFull K E ∧
      SatisfiesSharpSixExp K E ∧ SatisfiesStrongSixExp K E := by
  obtain ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃, h0, hadd, -, hi, hπ, hE0, hE1, hE2, hE3,
    hE4, hker, -, -, -, -, -, -, -, hAIL, -, -, -⟩ :=
    lock1_strongFourExp_insufficient_for_tet4_pi_cyclic_kernel N hN
  obtain ⟨hSR, h4F, hSh, hSt⟩ := lock1c_suite_of_ail h0 hadd hAIL
  exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃, h0, hadd, hi, hπ, hE0, hE1, hE2, hE3, hE4,
    hker, hAIL, hSR, h4F, hSh, hSt⟩

/-- **Lock 1C for `^4_λ (22/7) = N`** with cyclic kernel `τ ℤ`. -/
theorem lock1c_structuralRank_insufficient_for_tet4_22_div_7 (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      Transcendental ℚ τ ∧ IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧ Transcendental ℚ γ ∧
      ((E lam : Kˣ) : K) = (((22 : ℚ) / 7 : ℚ) : K) ∧
      ((E ((((22 : ℚ) / 7 : ℚ) : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      SatisfiesAIL K E ∧ SatisfiesStructuralRank K E ∧ SatisfiesStrongFourExpFull K E ∧
      SatisfiesSharpSixExp K E ∧ SatisfiesStrongSixExp K E := by
  obtain ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, h0, hadd, -, hτ, hβ, hβirr, hγ, hE1, hE2, hE3,
    hE4, hker, -, -, -, -, -, -, -, hAIL, -, -, -⟩ :=
    lock1_strongFourExp_insufficient_for_tet4_22_div_7 N hN
  obtain ⟨hSR, h4F, hSh, hSt⟩ := lock1c_suite_of_ail h0 hadd hAIL
  exact ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, h0, hadd, hτ, hβ, hβirr, hγ, hE1, hE2, hE3, hE4,
    hker, hAIL, hSR, h4F, hSh, hSt⟩


/-- **Lock 1C, all targets.** For every `N ≥ 2`, the three Lock-1 countermodels of
`lock1c_structuralRank_insufficient_for_*` exist simultaneously. -/
theorem lock1c_structuralRank_insufficient_all_targets (N : ℤ) (hN : 2 ≤ N) :
    (∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      i_K ^ (2 : ℕ) = -1 ∧ ((E (i_K * π_K) : Kˣ) : K) = -1 ∧ Transcendental ℚ π_K ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = (N : K) ∧
      SatisfiesAIL K E ∧ SatisfiesStructuralRank K E ∧ SatisfiesStrongFourExpFull K E ∧
      SatisfiesSharpSixExp K E ∧ SatisfiesStrongSixExp K E) ∧
    (∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧ ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
      (∀ x : K, E x = 1 ↔ ∃ k : ℤ, x = (k : K) * (2 * i_K * π_K)) ∧
      SatisfiesAIL K E ∧ SatisfiesStructuralRank K E ∧ SatisfiesStrongFourExpFull K E ∧
      SatisfiesSharpSixExp K E ∧ SatisfiesStrongSixExp K E) ∧
    (∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      Transcendental ℚ τ ∧ IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧ Transcendental ℚ γ ∧
      ((E lam : Kˣ) : K) = (((22 : ℚ) / 7 : ℚ) : K) ∧
      ((E ((((22 : ℚ) / 7 : ℚ) : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      SatisfiesAIL K E ∧ SatisfiesStructuralRank K E ∧ SatisfiesStrongFourExpFull K E ∧
      SatisfiesSharpSixExp K E ∧ SatisfiesStrongSixExp K E) :=
  ⟨lock1c_structuralRank_insufficient_for_tet2_pi N hN,
    lock1c_structuralRank_insufficient_for_tet4_pi N hN,
    lock1c_structuralRank_insufficient_for_tet4_22_div_7 N hN⟩

end S2b_TwoTowerInstanceAndLock1C

section S3_UniversalLock4C

/-- Evaluation matrix `(i, s) ↦ ∑ μ, A i μ * Γ s μ` of a `ℚ̄`-tangent map on lattice vectors. -/
noncomputable def tangentEvalMat {K : Type} [Field K] [CharZero K] {d m l : ℕ}
    (A : Matrix (Fin d) (Fin m) ↥(algebraicClosure ℚ K)) (Γ : Fin l → Fin m → K) :
    Matrix (Fin d) (Fin l) K :=
  Matrix.of fun i s => ∑ μ : Fin m, (A i μ : K) * Γ s μ

/-- Combined `(d₀ + d₁) × l` evaluation matrix: additive rows (`𝔾_a^{d₀}`, from `A`) on top of
multiplicative rows (`𝔾_m^{d₁}`, from `B`). Rule A1 (`ℚ̄`-defined tangent maps) is built into the
types of `A` and `B`. -/
noncomputable def evalLogMat {K : Type} [Field K] [CharZero K] {d₀ d₁ m l : ℕ}
    (A : Matrix (Fin d₀) (Fin m) ↥(algebraicClosure ℚ K))
    (B : Matrix (Fin d₁) (Fin m) ↥(algebraicClosure ℚ K)) (Γ : Fin l → Fin m → K) :
    Matrix (Fin (d₀ + d₁)) (Fin l) K :=
  Matrix.of fun i s =>
    Fin.addCases (motive := fun _ => K) (fun i => tangentEvalMat A Γ i s)
      (fun j => tangentEvalMat B Γ j s) i

/-- **Rule A2**: additive evaluations are algebraic and multiplicative evaluations are logarithms of
algebraic numbers. -/
def SatisfiesRuleA2 {K : Type} [Field K] [CharZero K] (E : K → Kˣ) {d₀ d₁ m l : ℕ}
    (A : Matrix (Fin d₀) (Fin m) ↥(algebraicClosure ℚ K))
    (B : Matrix (Fin d₁) (Fin m) ↥(algebraicClosure ℚ K)) (Γ : Fin l → Fin m → K) : Prop :=
  (∀ i s, IsAlgebraic ℚ (tangentEvalMat A Γ i s)) ∧ (∀ j s, tangentEvalMat B Γ j s ∈ logSet K E)

/-- Algebraic numbers lie in `span_{ℚ̄}({1} ∪ ℒ)`. -/
theorem mem_qbarSpanLogs_of_isAlgebraic {K : Type} [Field K] [CharZero K] (E : K → Kˣ) {x : K}
    (hx : IsAlgebraic ℚ x) : x ∈ qbarSpanLogs K E := by
  have h1 : (1 : K) ∈ qbarSpanLogs K E := Submodule.subset_span (Set.mem_insert _ _)
  have h2 := Submodule.smul_mem (qbarSpanLogs K E)
    (⟨x, mem_algebraicClosure_iff.mpr hx⟩ : ↥(algebraicClosure ℚ K)) h1
  have h3 : (⟨x, mem_algebraicClosure_iff.mpr hx⟩ : ↥(algebraicClosure ℚ K)) • (1 : K) = x := by
    change x * 1 = x
    exact mul_one x
  rwa [h3] at h2

/-- Logarithms of algebraic numbers lie in `span_{ℚ̄}({1} ∪ ℒ)`. -/
theorem mem_qbarSpanLogs_of_mem_logSet {K : Type} [Field K] [CharZero K] {E : K → Kˣ} {x : K}
    (hx : x ∈ logSet K E) : x ∈ qbarSpanLogs K E :=
  Submodule.subset_span (Set.mem_insert_of_mem _ hx)

/-- Every entry of `evalLogMat A B Γ` lies in `span_{ℚ̄}({1} ∪ ℒ)`. This is immediate from Rule A2
and does not use that `A`, `B` have `ℚ̄` entries. -/
theorem universal_lock4c_entries_mem_qbarSpanLogs {K : Type} [Field K] [CharZero K]
    {E : K → Kˣ} {d₀ d₁ m l : ℕ}
    {A : Matrix (Fin d₀) (Fin m) ↥(algebraicClosure ℚ K)}
    {B : Matrix (Fin d₁) (Fin m) ↥(algebraicClosure ℚ K)} {Γ : Fin l → Fin m → K}
    (hA2 : SatisfiesRuleA2 E A B Γ) :
    ∀ i s, evalLogMat A B Γ i s ∈ qbarSpanLogs K E := by
  intro i s
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · have h : evalLogMat A B Γ (Fin.castAdd d₁ i) s = tangentEvalMat A Γ i s := by
      simp only [evalLogMat, Matrix.of_apply, Fin.addCases_left]
    rw [h]
    exact mem_qbarSpanLogs_of_isAlgebraic E (hA2.1 i s)
  · have h : evalLogMat A B Γ (Fin.natAdd d₀ j) s = tangentEvalMat B Γ j s := by
      simp only [evalLogMat, Matrix.of_apply, Fin.addCases_right]
    rw [h]
    exact mem_qbarSpanLogs_of_mem_logSet (hA2.2 j s)

/-- Under `(AIL)`, `evalLogMat A B Γ` obeys structural rank for every `(d₀, d₁, m, l)`. -/
theorem universal_lock4c_obeys_structuralRank {K : Type} [Field K] [CharZero K]
    {E : K → Kˣ} (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b)
    (hAIL : SatisfiesAIL K E) {d₀ d₁ m l : ℕ}
    {A : Matrix (Fin d₀) (Fin m) ↥(algebraicClosure ℚ K)}
    {B : Matrix (Fin d₁) (Fin m) ↥(algebraicClosure ℚ K)} {Γ : Fin l → Fin m → K}
    (hA2 : SatisfiesRuleA2 E A B Γ) :
    MatrixObeysStructuralRank K E (evalLogMat A B Γ) :=
  exists_algIndep_log_basis_for_matrix h0 hadd hAIL _ (universal_lock4c_entries_mem_qbarSpanLogs hA2)

/-- An injective `A.mulVec` over a field has a left-inverse matrix `L * A = 1`. -/
theorem exists_left_inverse_of_injective_mulVec {k : Type*} [Field k] {d m : ℕ}
    (A : Matrix (Fin d) (Fin m) k) (hA : Function.Injective A.mulVec) :
    ∃ L : Matrix (Fin m) (Fin d) k, L * A = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' A)
    (LinearMap.ker_eq_bot.mpr hA)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have h1 : LinearMap.toMatrix' (g ∘ₗ Matrix.toLin' A) = 1 := by
    rw [hg, LinearMap.toMatrix'_id]
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin'] at h1

/-- If `A` (over `ℚ̄`) has injective `mulVec` and `A v` has algebraic coordinates for `v ∈ K^m`,
then every coordinate of `v` is algebraic. -/
theorem isAlgebraic_of_injective_tangent {K : Type} [Field K] [CharZero K] {d m : ℕ}
    (A : Matrix (Fin d) (Fin m) ↥(algebraicClosure ℚ K)) (hA : Function.Injective A.mulVec)
    (v : Fin m → K) (hv : ∀ i, IsAlgebraic ℚ (∑ μ : Fin m, (A i μ : K) * v μ)) (μ : Fin m) :
    IsAlgebraic ℚ (v μ) := by
  classical
  obtain ⟨L, hL⟩ := exists_left_inverse_of_injective_mulVec A hA
  have key : ∀ μ ν : Fin m, ∑ i, (L μ i : K) * (A i ν : K) = if μ = ν then 1 else 0 := by
    intro μ ν
    have h1 := congrArg (fun M => ((M μ ν : ↥(algebraicClosure ℚ K)) : K)) hL
    simp only [Matrix.mul_apply, Matrix.one_apply] at h1
    push_cast at h1
    rw [h1]
    split_ifs <;> rfl
  have hv_eq : v μ = ∑ i, (L μ i : K) * ∑ ν, (A i ν : K) * v ν := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, key]
    simp
  simp only [← mem_algebraicClosure_iff] at hv ⊢
  rw [hv_eq]
  exact sum_mem fun i _ => mul_mem (L μ i).2 (hv i)

/-- **Multiplicative collapse.** With `A.mulVec` injective, Rule A2 forces every `Γ s μ` to be
algebraic; then under Hermite–Lindemann every multiplicative exponent `∑ μ, B j μ * Γ s μ` is `0`.
Generalizes `lock4b_ga_gm2_no_algebraic_point_and_tangent` to all dimensions. -/
theorem universal_lock4c_injective_additive_kills_mult {K : Type} [Field K] [CharZero K]
    {E : K → Kˣ} (hHL : SatisfiesHermiteLindemann K E) {d₀ d₁ m l : ℕ}
    {A : Matrix (Fin d₀) (Fin m) ↥(algebraicClosure ℚ K)}
    {B : Matrix (Fin d₁) (Fin m) ↥(algebraicClosure ℚ K)} {Γ : Fin l → Fin m → K}
    (hA2 : SatisfiesRuleA2 E A B Γ) (hA : Function.Injective A.mulVec) :
    (∀ s μ, IsAlgebraic ℚ (Γ s μ)) ∧ ∀ j s, tangentEvalMat B Γ j s = 0 := by
  have hΓ : ∀ s μ, IsAlgebraic ℚ (Γ s μ) := fun s μ =>
    isAlgebraic_of_injective_tangent A hA (Γ s) (fun i => hA2.1 i s) μ
  refine ⟨hΓ, fun j s => ?_⟩
  by_contra hne
  have halg : IsAlgebraic ℚ (tangentEvalMat B Γ j s) := by
    rw [← mem_algebraicClosure_iff]
    show ∑ μ : Fin m, (B j μ : K) * Γ s μ ∈ algebraicClosure ℚ K
    exact sum_mem fun μ _ => mul_mem (B j μ).2 (mem_algebraicClosure_iff.mpr (hΓ s μ))
  exact hHL _ hne halg (hA2.2 j s)

/-- **Universal Lock 4C** in `(K, E)`, for all `d₀, d₁, m, l`: under Rule A2 the evaluation matrix has
entries in `span_{ℚ̄}({1} ∪ ℒ)`, obeys structural rank, and injective additive tangent maps force
multiplicative collapse. -/
def SatisfiesUniversalLock4C (K : Type) [Field K] [CharZero K] (E : K → Kˣ) : Prop :=
  ∀ (d₀ d₁ m l : ℕ) (A : Matrix (Fin d₀) (Fin m) ↥(algebraicClosure ℚ K))
    (B : Matrix (Fin d₁) (Fin m) ↥(algebraicClosure ℚ K)) (Γ : Fin l → Fin m → K),
    SatisfiesRuleA2 E A B Γ →
      (∀ i s, evalLogMat A B Γ i s ∈ qbarSpanLogs K E) ∧
      MatrixObeysStructuralRank K E (evalLogMat A B Γ) ∧
      (Function.Injective A.mulVec →
        (∀ s μ, IsAlgebraic ℚ (Γ s μ)) ∧ ∀ j s, tangentEvalMat B Γ j s = 0)

/-- `(AIL)` implies Universal Lock 4C. -/
theorem universal_lock4c_of_ail {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b) (hAIL : SatisfiesAIL K E) :
    SatisfiesUniversalLock4C K E := fun _ _ _ _ _ _ _ hA2 =>
  ⟨universal_lock4c_entries_mem_qbarSpanLogs hA2,
    universal_lock4c_obeys_structuralRank h0 hadd hAIL hA2,
    universal_lock4c_injective_additive_kills_mult
      (satisfiesHermiteLindemann_of_satisfiesAIL hAIL) hA2⟩

/-- Hermite–Lindemann on `(ℂ, exp)`. -/
theorem satisfiesHermiteLindemann_complex : SatisfiesHermiteLindemann ℂ complexExpUnit :=
  fun _ ha halg => PiTower.transcendental_exp_of_isAlgebraic_ne_zero halg ha

/-- On `(ℂ, exp)` the injective-additive part of Lock 4C holds unconditionally. -/
theorem universal_lock4c_injective_kills_mult_complex {d₀ d₁ m l : ℕ}
    {A : Matrix (Fin d₀) (Fin m) ↥(algebraicClosure ℚ ℂ)}
    {B : Matrix (Fin d₁) (Fin m) ↥(algebraicClosure ℚ ℂ)} {Γ : Fin l → Fin m → ℂ}
    (hA2 : SatisfiesRuleA2 complexExpUnit A B Γ) (hA : Function.Injective A.mulVec) :
    (∀ s μ, IsAlgebraic ℚ (Γ s μ)) ∧ ∀ j s, tangentEvalMat B Γ j s = 0 :=
  universal_lock4c_injective_additive_kills_mult satisfiesHermiteLindemann_complex hA2 hA

end S3_UniversalLock4C

section S3b_Lock4CInLock1Models

/-- **Universal Lock 4C in all three Lock-1 countermodels** (`π_K^{π_K} = N`, `^4 π_K = N` cyclic
kernel, `^4_λ(22/7) = N`), for every `(d₀, d₁, m, l)`. No `ℚ̄`-tangent commutative-group
configuration on `𝔾_a^{d₀} × 𝔾_m^{d₁}` can refute these equations in arbitrary exponential fields. -/
theorem universal_lock4c_holds_in_lock1_models (N : ℤ) (hN : 2 ≤ N) :
    (∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      i_K ^ (2 : ℕ) = -1 ∧ ((E (i_K * π_K) : Kˣ) : K) = -1 ∧ Transcendental ℚ π_K ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = (N : K) ∧
      SatisfiesAIL K E ∧ SatisfiesStructuralRank K E ∧ SatisfiesUniversalLock4C K E) ∧
    (∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧ ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
      (∀ x : K, E x = 1 ↔ ∃ k : ℤ, x = (k : K) * (2 * i_K * π_K)) ∧
      SatisfiesAIL K E ∧ SatisfiesStructuralRank K E ∧ SatisfiesUniversalLock4C K E) ∧
    (∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      Transcendental ℚ τ ∧ IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧ Transcendental ℚ γ ∧
      ((E lam : Kˣ) : K) = (((22 : ℚ) / 7 : ℚ) : K) ∧
      ((E ((((22 : ℚ) / 7 : ℚ) : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      SatisfiesAIL K E ∧ SatisfiesStructuralRank K E ∧ SatisfiesUniversalLock4C K E) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, h0, hadd, hi, hEiπ, hπ, hEℓ, htop, hAIL, hSR,
      -, -, -⟩ := lock1c_structuralRank_insufficient_for_tet2_pi N hN
    exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, h0, hadd, hi, hEiπ, hπ, hEℓ, htop, hAIL, hSR,
      universal_lock4c_of_ail h0 hadd hAIL⟩
  · obtain ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃, h0, hadd, hi, hπ, hE0, hE1, hE2, hE3,
      hE4, hker, hAIL, hSR, -, -, -⟩ := lock1c_structuralRank_insufficient_for_tet4_pi N hN
    exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃, h0, hadd, hi, hπ, hE0, hE1, hE2, hE3, hE4,
      hker, hAIL, hSR, universal_lock4c_of_ail h0 hadd hAIL⟩
  · obtain ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, h0, hadd, hτ, hβ, hβirr, hγ, hE1, hE2, hE3,
      hE4, hker, hAIL, hSR, -, -, -⟩ := lock1c_structuralRank_insufficient_for_tet4_22_div_7 N hN
    exact ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, h0, hadd, hτ, hβ, hβirr, hγ, hE1, hE2, hE3, hE4,
      hker, hAIL, hSR, universal_lock4c_of_ail h0 hadd hAIL⟩

end S3b_Lock4CInLock1Models

section S4_NonAlgTangentEscapeAndO3

/-- The exponents for `2^{2^{√2}}` lie on the line `t ↦ t (1, √2, 2^{√2})` at `t = log 2`. -/
theorem twoTowerSqrt2Exponents_eq_tangent :
    twoTowerSqrt2Exponents =
      fun k => Real.log 2 * ![1, Real.sqrt 2, (2 : ℝ) ^ Real.sqrt 2] k := by
  funext k
  fin_cases k <;> simp [twoTowerSqrt2Exponents] <;> ring

/-- The exponents for `^4 r` lie on the line `t ↦ t (1, ^2 r, ^3 r)` at `t = log r`. -/
theorem ratTowerExponents_eq_tangent (r : ℚ) :
    ratTowerExponents r =
      fun k => Real.log (r : ℝ) *
        ![1, PiTower.tetration (r : ℝ) 2, PiTower.tetration (r : ℝ) 3] k := by
  funext k
  fin_cases k <;> simp [ratTowerExponents] <;> ring

/-- `22/7` is not an integer. -/
theorem not_int_22_div_7 : ¬ ∃ m : ℤ, ((22 : ℚ) / 7) = (m : ℚ) := by
  rintro ⟨m, hm⟩
  have h1 : (22 : ℤ) = 7 * m := by
    have hq : (22 : ℚ) = (7 : ℚ) * (m : ℚ) := by linarith
    exact_mod_cast hq
  omega

/-- **Non-`ℚ̄`-tangent escape (conditional).** The tangent directions `(1, √2, 2^{√2})` and
`(1, ^2(22/7), ^3(22/7))` on `𝔾_m³` have a transcendental coordinate, so Rule A1 fails and Lock 4C
does not apply; pointwise real Schanuel at these points (explicit hypotheses `RealSchanuelAt`)
does refute `2^{2^{√2}} ∈ ℚ̄` and gives `T_R5_4b`. Tag: `restatement (conditional)`. -/
theorem nonAlgTangent_gm3_escapes_lock1 :
    (twoTowerSqrt2Exponents =
      fun k => Real.log 2 * ![1, Real.sqrt 2, (2 : ℝ) ^ Real.sqrt 2] k) ∧
    Transcendental ℚ ((2 : ℝ) ^ Real.sqrt 2) ∧
    (RealSchanuelAt twoTowerSqrt2Exponents →
      Transcendental ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))) ∧
    (ratTowerExponents (22 / 7) =
      fun k => Real.log (((22 / 7 : ℚ) : ℝ)) *
        ![1, PiTower.tetration (((22 / 7 : ℚ) : ℝ)) 2,
          PiTower.tetration (((22 / 7 : ℚ) : ℝ)) 3] k) ∧
    Transcendental ℚ ((PiTower.tetration (((22 / 7 : ℚ) : ℝ)) 3 : ℝ) : ℂ) ∧
    (RealSchanuelAt (ratTowerExponents (22 / 7)) → PiTower.FrozenRound5.T_R5_4b) := by
  refine ⟨twoTowerSqrt2Exponents_eq_tangent, transcendental_two_rpow_sqrt_two,
    realSchanuelAt3_implies_transcendental_two_tower_sqrt2, ratTowerExponents_eq_tangent _, ?_,
    realSchanuelAt3_22_div_7_implies_T_R5_4b⟩
  have h := o3_fourExp_rat_tower_grid_vacuous (22 / 7) (by norm_num) not_int_22_div_7
  obtain ⟨-, -, -, h01, -, htr⟩ := h
  rw [h01] at htr
  exact htr

/-- **O3 (injectivity needed).** On `(ℂ, exp)` with `A = (1, 0)`, `B = !![0, 1; 0, 2]`,
`Γ 0 = (0, log 2)`: Hermite–Lindemann and Rule A2 hold, `A.mulVec` is not injective, and the
multiplicative logs are `log 2 ≠ 0` and `2 log 2`. -/
theorem o3_non_injective_A_allows_nonzero_mult :
    let A : Matrix (Fin 1) (Fin 2) ↥(algebraicClosure ℚ ℂ) := !![1, 0]
    let B : Matrix (Fin 2) (Fin 2) ↥(algebraicClosure ℚ ℂ) := !![0, 1; 0, 2]
    let Γ : Fin 1 → Fin 2 → ℂ := ![![0, (Real.log 2 : ℂ)]]
    SatisfiesHermiteLindemann ℂ complexExpUnit ∧ SatisfiesRuleA2 complexExpUnit A B Γ ∧
    ¬ Function.Injective A.mulVec ∧
    tangentEvalMat B Γ 0 0 = (Real.log 2 : ℂ) ∧
    tangentEvalMat B Γ 1 0 = 2 * (Real.log 2 : ℂ) ∧
    tangentEvalMat B Γ 0 0 ≠ 0 := by
  intro A B Γ
  have hlog2 : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
  have hc2 : ((2 : ↥(algebraicClosure ℚ ℂ)) : ℂ) = 2 := rfl
  have halg2 : IsAlgebraic ℚ (2 : ℂ) := by
    simpa using PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.isAlgebraic_complex_nat 2
  have hB0 : tangentEvalMat B Γ 0 0 = (Real.log 2 : ℂ) := by
    simp [tangentEvalMat, B, Γ, Fin.sum_univ_two]
  have hB1 : tangentEvalMat B Γ 1 0 = 2 * (Real.log 2 : ℂ) := by
    simp [tangentEvalMat, B, Γ, Fin.sum_univ_two, hc2]
  have hexp2 : Complex.exp (Real.log 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log two_pos]
    norm_num
  refine ⟨satisfiesHermiteLindemann_complex, ⟨?_, ?_⟩, ?_, hB0, hB1, hB0 ▸ hlog2⟩
  · intro i s
    have h : tangentEvalMat A Γ i s = 0 := by
      fin_cases i; fin_cases s
      simp [tangentEvalMat, A, Γ, Fin.sum_univ_two]
    rw [h]
    exact isAlgebraic_zero
  · intro j s
    fin_cases s
    fin_cases j
    · change IsAlgebraic ℚ (Complex.exp (tangentEvalMat B Γ 0 0))
      rw [hB0, hexp2]
      exact halg2
    · change IsAlgebraic ℚ (Complex.exp (tangentEvalMat B Γ 1 0))
      rw [hB1, two_mul, Complex.exp_add, hexp2]
      exact halg2.mul halg2
  · intro hinj
    have h : A.mulVec ![0, 1] = A.mulVec 0 := by
      ext i
      fin_cases i
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h2 := congrFun (hinj h) 1
    simp at h2

/-- **O3 (`AIL` needed).** For the trivial homomorphism `E = 1` on `ℂ`: `ℒ = ℂ`, `AIL` fails, and at
`u = (π, π²)` the matrix `!![1, π; π, π²]` (determinant `0`) is the evaluation of
`!![1, X₀; X₀, X₁]` (determinant `X₁ - X₀² ≠ 0`), so `SatisfiesStructuralRank` fails. Proved for the
all-representations form; the existence form `MatrixObeysStructuralRank` is not refuted here. -/
theorem o3_structuralRank_fails_without_ail :
    let E : ℂ → ℂˣ := fun _ => 1
    let u : Fin 2 → ℂ := ![(Real.pi : ℂ), (Real.pi : ℂ) ^ 2]
    let c : Matrix (Fin 2) (Fin 2) ↥(algebraicClosure ℚ ℂ) := !![1, 0; 0, 0]
    let a : Fin 2 → Fin 2 → Fin 2 → ↥(algebraicClosure ℚ ℂ) :=
      ![![![0, 0], ![1, 0]], ![![1, 0], ![0, 1]]]
    E 0 = 1 ∧ (∀ x y : ℂ, E (x + y) = E x * E y) ∧ logSet ℂ E = Set.univ ∧
    ¬ SatisfiesAIL ℂ E ∧ LinearIndependent ℚ u ∧
    (affinePolyMat c a).map (MvPolynomial.aeval u) =
      !![1, (Real.pi : ℂ); (Real.pi : ℂ), (Real.pi : ℂ) ^ 2] ∧
    (!![1, (Real.pi : ℂ); (Real.pi : ℂ), (Real.pi : ℂ) ^ 2] : Matrix (Fin 2) (Fin 2) ℂ).det = 0 ∧
    (affinePolyMat c a).det ≠ 0 ∧ ¬ SatisfiesStructuralRank ℂ E := by
  intro E u c a
  have hlogSet : logSet ℂ E = Set.univ := by
    ext x
    simp only [logSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true, E, Units.val_one]
    exact isAlgebraic_one
  have hnotAIL : ¬ SatisfiesAIL ℂ E := by
    intro h
    have hli1 : LinearIndependent ℚ ![(1 : ℂ)] := linearIndependent_unique_iff.2 (by simp)
    have hind := h ![(1 : ℂ)] hli1 (fun _ => by simp only [E, Units.val_one]; exact isAlgebraic_one)
    exact hind.transcendental 0 (by simpa using isAlgebraic_one)
  have hπ : Transcendental ℚ (Real.pi : ℂ) :=
    PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.transcendental_ofReal
      PiTower.transcendental_pi
  have hπ0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hli : LinearIndependent ℚ u := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    simp only [Rat.smul_def] at hst
    have h1 : ((s : ℂ) + (t : ℂ) * (Real.pi : ℂ)) * (Real.pi : ℂ) = 0 := by
      linear_combination hst
    have h2 := (mul_eq_zero.mp h1).resolve_right hπ0
    by_cases ht : t = 0
    · subst ht
      simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h2
      exact ⟨h2, rfl⟩
    · exfalso
      have htC : (t : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr ht
      have heq : (Real.pi : ℂ) = (((-s / t : ℚ)) : ℂ) := by
        push_cast
        field_simp
        linear_combination h2
      apply hπ
      rw [heq]
      simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-s / t)
  have hmap : (affinePolyMat c a).map (MvPolynomial.aeval u) =
      !![1, (Real.pi : ℂ); (Real.pi : ℂ), (Real.pi : ℂ) ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [affinePolyMat_apply, c, a, u, Fin.sum_univ_two]
  have hdetM : (!![1, (Real.pi : ℂ); (Real.pi : ℂ), (Real.pi : ℂ) ^ 2] :
      Matrix (Fin 2) (Fin 2) ℂ).det = 0 := by
    rw [Matrix.det_fin_two_of]
    ring
  have hdetP : (affinePolyMat c a).det ≠ 0 := by
    intro h
    have h1 := congrArg (MvPolynomial.eval ![(0 : ↥(algebraicClosure ℚ ℂ)), 1]) h
    rw [RingHom.map_det, map_zero, Matrix.det_fin_two] at h1
    simp [affinePolyMat_apply, c, a, Fin.sum_univ_two] at h1
  refine ⟨rfl, fun _ _ => (mul_one 1).symm, hlogSet, hnotAIL, hli, hmap, hdetM, hdetP, ?_⟩
  intro hSR
  obtain ⟨hminor, -⟩ := hSR 2 2 2 u hli (fun k => by rw [hlogSet]; trivial) c a
  have h := (hminor 2 id id).mp
  rw [Matrix.submatrix_id_id, Matrix.submatrix_id_id, hmap] at h
  exact hdetP (h hdetM)

end S4_NonAlgTangentEscapeAndO3

end PiTower.MoonshotStructuralRankAndUniversalLock4c
