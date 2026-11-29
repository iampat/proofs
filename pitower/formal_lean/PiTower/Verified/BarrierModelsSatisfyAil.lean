import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import PiTower.Verified.FrozenRound3
import PiTower.Verified.FrozenRound3Check
import PiTower.Verified.FrozenRound4
import PiTower.Verified.FrozenRound4Check

/-!
# R5.10a: both height-4 exponential-field barrier models satisfy (AIL), (Baker), (4E), (5E), (6E)

`PiTower.FrozenRound3.T_T4_2` (proved by `frozen_T4_2`) and `PiTower.FrozenRound4.T_R4_1b`
(proved by `frozen_R4_1b`) build countable algebraically closed exponential fields `(K, E)` with
`^4 π_K = N` (resp. `^4_λ r = N`). Their docstrings say in prose that `(K, E)` satisfies
(AIL), (Baker), (4E) and (6E); the formal statements stop at Zilber's predimension inequality
`δ_{ℚ̄}(V) ≥ 0` on every finite-dimensional `V` with `¬ D₀ ≤ V`. This module closes that gap.

* `satisfiesAIL_of_predim_avoiding_subspace` (master lemma): if `E` is a homomorphism,
  `δ_{ℚ̄}(V) ≥ 0` holds whenever `¬ D₀ ≤ V`, and some `d₀ ∈ D₀` has `E d₀` transcendental,
  then `(K, E)` satisfies (AIL). Proof: for `ℚ`-independent `λ` with every `E λᵢ` algebraic,
  every `E v` (`v ∈ V = span_ℚ λ`) is algebraic (`E` is a hom and `ℚ̄` is a field), so
  `d₀ ∉ V`; then `n = dim V ≤ trdeg_{ℚ̄} ℚ̄(V ∪ E V) = trdeg_{ℚ̄} ℚ̄(λ)`, which forces `λ` to be a
  transcendence basis of `ℚ̄(λ)`, hence algebraically independent over `ℚ̄` and over `ℚ`.
* Abstract (HL) from (AIL), (GS) from (Baker), (5E) from (4E) (trivially: the 4E disjunct).
* `t4_2_barrier_full_transcendence_suite`, `r4_1b_barrier_full_transcendence_suite`: the
  tower data of each barrier model together with (AIL) ∧ (HL) ∧ (GS) ∧ (Baker) ∧ (4E) ∧ (5E) ∧ (6E).
  (Baker), (4E), (6E) come from `frozen_R4_1a` (`(AIL) ⇒ (Baker) ∧ (4E) ∧ (6E)`).
* O3: the transcendental anchor cannot be dropped from the master lemma
  (`o3_transcendental_anchor_necessary`, a non-vacuous instance with `D₀ = ⊤` on `(ℚ, 1)`),
  and height 1 is already excluded by `Transcendental ℚ π_K` alone (`o3_barrier_fails_at_height_1`).

Lindemann–Weierstrass is NOT derived: (AIL) constrains logarithms of algebraic numbers only.
-/

namespace PiTower.BarrierModelsSatisfyAil

open PiTower.FrozenRound4
open scoped Cardinal

/-! ## Section 1: abstract transcendence properties not in `FrozenRound4` -/

/-- Abstract Hermite–Lindemann property: `E a` is transcendental for every non-zero algebraic `a`. -/
def SatisfiesHermiteLindemann (F : Type) [Field F] [CharZero F] (E : F → Fˣ) : Prop :=
  ∀ a : F, a ≠ 0 → IsAlgebraic ℚ a → Transcendental ℚ ((E a : Fˣ) : F)

/-- Abstract Gelfond–Schneider property: if `a ≠ 0` and `E a` is algebraic, then `E (b * a)`
is transcendental for every algebraic irrational `b` (`E (b * a)` plays `α ^ b` with `α = E a`). -/
def SatisfiesGelfondSchneider (F : Type) [Field F] [CharZero F] (E : F → Fˣ) : Prop :=
  ∀ a b : F, a ≠ 0 → IsAlgebraic ℚ ((E a : Fˣ) : F) → IsAlgebraic ℚ b →
    (¬ ∃ q : ℚ, (q : F) = b) → Transcendental ℚ ((E (b * a) : Fˣ) : F)

/-- Abstract Five Exponentials property `(5E)` (Waldschmidt's shape): for `ℚ`-independent
`x`, `y` and algebraic `γ ≠ 0`, one of `E (xᵢ yⱼ)` or `E (γ x₁ / x₀)` is transcendental. -/
def SatisfiesFiveExp (F : Type) [Field F] [CharZero F] (E : F → Fˣ) : Prop :=
  ∀ (x y : Fin 2 → F) (γ : F),
    LinearIndependent ℚ x → LinearIndependent ℚ y → γ ≠ 0 → IsAlgebraic ℚ γ →
    (∃ i j : Fin 2, Transcendental ℚ ((E (x i * y j) : Fˣ) : F)) ∨
      Transcendental ℚ ((E (γ * x 1 * (x 0)⁻¹) : Fˣ) : F)

variable {K : Type} [Field K] [CharZero K]

/-! ## Section 2: homomorphism identities -/

omit [CharZero K] in
theorem E_nsmul {E : K → Kˣ} (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b)
    (n : ℕ) (x : K) : E (n • x) = E x ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [succ_nsmul, hadd, ih, pow_succ]

omit [CharZero K] in
theorem E_neg {E : K → Kˣ} (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b)
    (x : K) : E (-x) = (E x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hadd, neg_add_cancel, h0]

omit [CharZero K] in
theorem E_zsmul {E : K → Kˣ} (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b)
    (k : ℤ) (x : K) : E (k • x) = E x ^ k := by
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul, E_nsmul h0 hadd, zpow_natCast]
  | negSucc n => rw [negSucc_zsmul, E_neg h0 hadd, E_nsmul h0 hadd, zpow_negSucc]

/-- `E` maps the `ℚ`-span of a set with algebraic `E`-values to algebraic values. -/
theorem isAlgebraic_E_of_mem_span {E : K → Kˣ} (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) {S : Set K}
    (hS : ∀ s ∈ S, IsAlgebraic ℚ ((E s : Kˣ) : K)) {v : K} (hv : v ∈ Submodule.span ℚ S) :
    IsAlgebraic ℚ ((E v : Kˣ) : K) := by
  simp only [← mem_algebraicClosure_iff] at hS ⊢
  induction hv using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => rw [h0, Units.val_one]; exact one_mem _
  | add x y _ _ hx hy => rw [hadd, Units.val_mul]; exact mul_mem hx hy
  | smul q x _ hx =>
    rw [mem_algebraicClosure_iff]
    have hden : ((q.den : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    have hkey : (q.den : ℕ) • (q • x) = (q.num : ℤ) • x := by
      rw [nsmul_eq_mul, zsmul_eq_mul, Rat.smul_def, ← mul_assoc, Rat.cast_def,
        mul_div_cancel₀ _ hden]
    have hpow : ((E (q • x) : Kˣ) : K) ^ q.den = ((E x : Kˣ) : K) ^ q.num := by
      rw [← Units.val_pow_eq_pow_val, ← E_nsmul h0 hadd, hkey, E_zsmul h0 hadd,
        Units.val_zpow_eq_zpow_val]
    refine IsAlgebraic.of_pow q.pos ?_
    rw [hpow, ← mem_algebraicClosure_iff]
    exact zpow_mem hx _

/-! ## Section 3: the master predimension-to-(AIL) lemma -/

/-- The Round 3 and Round 4 copies of `ZilberPredimNonnegOverQBar` are the same proposition. -/
theorem zilberPredim_round3_iff_round4 {D : Submodule ℚ K} (E : D → Kˣ)
    (V : Submodule ℚ K) (hVD : V ≤ D) :
    PiTower.FrozenRound3.ZilberPredimNonnegOverQBar E V hVD ↔
      ZilberPredimNonnegOverQBar E V hVD :=
  Iff.rfl

/-- **Master lemma.** Predimension non-negativity off `D₀` plus a transcendental `E`-value on
`D₀` gives (AIL). -/
theorem satisfiesAIL_of_predim_avoiding_subspace (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) (D₀ : Submodule ℚ K)
    (hanchor : ∃ d₀ ∈ D₀, Transcendental ℚ ((E d₀ : Kˣ) : K))
    (hpredim : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
      ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top) :
    SatisfiesAIL K E := by
  intro n lam hli halg
  set V : Submodule ℚ K := Submodule.span ℚ (Set.range lam) with hVdef
  have hV : ∀ v ∈ V, IsAlgebraic ℚ ((E v : Kˣ) : K) := fun v hv =>
    isAlgebraic_E_of_mem_span h0 hadd (by rintro _ ⟨i, rfl⟩; exact halg i) hv
  have hnot : ¬ D₀ ≤ V := by
    rintro hle
    obtain ⟨d₀, hd, htr⟩ := hanchor
    exact htr (hV d₀ (hle hd))
  have hfin : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range lam)
  have hP := hpredim V hfin hnot
  unfold ZilberPredimNonnegOverQBar at hP
  have hrank : Module.rank ℚ V = n := by
    rw [hVdef, rank_span hli, Cardinal.mk_range_eq _ hli.injective, Cardinal.mk_fin]
  set Qb := algebraicClosure ℚ K
  have hadj : IntermediateField.adjoin (E := K) ↥Qb
      (expGraphSet (D := ⊤) (fun x => E x.1) V le_top) =
      IntermediateField.adjoin (E := K) ↥Qb (Set.range lam) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro z (hz | ⟨⟨v, hv⟩, rfl⟩)
      · have hzV : z ∈ V := hz
        clear hz
        induction hzV using Submodule.span_induction with
        | mem x hx => exact IntermediateField.subset_adjoin _ _ hx
        | zero => exact zero_mem _
        | add x y _ _ hx hy => exact add_mem hx hy
        | smul q x _ hx =>
          rw [Rat.smul_def]
          exact mul_mem (SubfieldClass.ratCast_mem _ q) hx
      · exact IntermediateField.algebraMap_mem _
          (⟨_, mem_algebraicClosure_iff.2 (hV v hv)⟩ : ↥Qb)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin _ _
        (Or.inl (Submodule.subset_span ⟨i, rfl⟩))
  rw [hadj, hrank] at hP
  set S : Set K := Set.range lam
  set M := IntermediateField.adjoin (E := K) ↥Qb S
  let fL : S → M := fun s => ⟨s.1, IntermediateField.subset_adjoin _ _ s.2⟩
  let xM : Fin n → M := fun i => ⟨lam i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hrange : Set.range xM = Set.range fL := by
    ext m
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨lam i, ⟨i, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨_, ⟨i, rfl⟩⟩, rfl⟩
      exact ⟨i, rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin ↥Qb (Set.range xM)) M := by
    rw [hrange]
    exact PiTower.ExponentialFieldBarrier.isAlgebraic_algebraAdjoin_intermediateField S
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ↥Qb xM
    (by rw [Cardinal.mk_fin]; exact hP)
  have hai : AlgebraicIndependent ↥Qb lam := hb.1.map' (f := M.val) Subtype.val_injective
  exact hai.restrictScalars (algebraMap ℚ ↥Qb).injective

/-! ## Section 4: consequences of (AIL) and (Baker) -/

/-- (AIL) ⇒ (HL): apply (AIL) to the one-element family `![a]`. -/
theorem satisfiesHermiteLindemann_of_satisfiesAIL {E : K → Kˣ} (h : SatisfiesAIL K E) :
    SatisfiesHermiteLindemann K E := by
  intro a ha halg hE
  have hli : LinearIndependent ℚ ![a] := linearIndependent_unique_iff.2 (by simpa using ha)
  have hai := h ![a] hli (fun i => by fin_cases i; simpa using hE)
  exact hai.transcendental 0 (by simpa using halg)

/-- (Baker) ⇒ (GS): `b * a - b • a = 0` is a `ℚ̄`-linear relation among `1, a, b * a`. -/
theorem satisfiesGelfondSchneider_of_satisfiesBaker {E : K → Kˣ} (h : SatisfiesBaker K E) :
    SatisfiesGelfondSchneider K E := by
  intro a b ha hEa hb hirr hEba
  have hli : LinearIndependent ℚ ![a, b * a] := by
    refine PiTower.AbstractExpImplications.linInd_pair (fun s t hst => ?_)
    have h1 : ((s : K) + (t : K) * b) * a = 0 := by rw [← hst]; ring
    have h2 : (s : K) + (t : K) * b = 0 := (mul_eq_zero.1 h1).resolve_right ha
    by_cases ht : t = 0
    · subst ht
      simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h2
      exact ⟨h2, rfl⟩
    · exfalso
      refine hirr ⟨-s / t, ?_⟩
      have htK : (t : K) ≠ 0 := Rat.cast_ne_zero.mpr ht
      rw [Rat.cast_div, Rat.cast_neg, div_eq_iff htK]
      linear_combination -h2
  have hB := h ![a, b * a] hli (fun i => by fin_cases i <;> simpa)
  let bQ : ↥(algebraicClosure ℚ K) := ⟨b, mem_algebraicClosure_iff.2 hb⟩
  have hz := Fintype.linearIndependent_iff.1 hB ![0, bQ, -1] (by
    simp [Fin.sum_univ_three, bQ, Algebra.smul_def])
  have h2 := hz 2
  simp at h2

/-- (4E) ⇒ (5E): the first disjunct already holds. -/
theorem satisfiesFiveExp_of_satisfiesFourExp {E : K → Kˣ} (h : SatisfiesFourExp K E) :
    SatisfiesFiveExp K E :=
  fun x y _ hx hy _ _ => Or.inl (h x y hx hy)

/-- From (AIL) on an algebraically closed field: the full abstract suite. -/
theorem fullSuite_of_satisfiesAIL [IsAlgClosed K] {E : K → Kˣ}
    (hadd : ∀ a b : K, E (a + b) = E a * E b) (hAIL : SatisfiesAIL K E) :
    SatisfiesAIL K E ∧ SatisfiesHermiteLindemann K E ∧ SatisfiesGelfondSchneider K E ∧
      SatisfiesBaker K E ∧ SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧
      SatisfiesSixExp K E := by
  obtain ⟨hB, h4, h6⟩ := PiTower.FrozenRound4.frozen_R4_1a K E hadd hAIL
  exact ⟨hAIL, satisfiesHermiteLindemann_of_satisfiesAIL hAIL,
    satisfiesGelfondSchneider_of_satisfiesBaker hB, hB, h4,
    satisfiesFiveExp_of_satisfiesFourExp h4, h6⟩

/-! ## Section 5: the two barrier models -/

/-- **T4.2 barrier, full suite.** For every `N ≥ 2` there is a countable algebraically closed
char-0 exponential field with kernel `2 i_K π_K ℤ`, `π_K` transcendental and `^4 π_K = N`
(`E ℓ = π_K`, `E (π_K ℓ) = w₂`, `E (w₂ ℓ) = w₃`, `E (w₃ ℓ) = N`) satisfying
(AIL), (HL), (GS), (Baker), (4E), (5E) and (6E). -/
theorem t4_2_barrier_full_transcendence_suite : ∀ N : ℤ, 2 ≤ N →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
      (∀ x : K, E x = 1 ↔ ∃ k : ℤ, x = (k : K) * (2 * i_K * π_K)) ∧
      SatisfiesAIL K E ∧ SatisfiesHermiteLindemann K E ∧ SatisfiesGelfondSchneider K E ∧
      SatisfiesBaker K E ∧ SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧
      SatisfiesSixExp K E := by
  intro N hN
  obtain ⟨K, _, _, _, _, E, i_K, π_K, ℓ, w₂, w₃, D₀, y, h0, hadd, hsurj, hy0, hy1, hy2, hy3,
    hy4, hE0, hE1, hE2, hE3, hE4, hi, hπ, _, _, hker, hpred⟩ :=
    PiTower.FrozenRound3.frozen_T4_2 N hN
  have hAIL : SatisfiesAIL K E := by
    refine satisfiesAIL_of_predim_avoiding_subspace E h0 hadd D₀ ⟨y 1, (y 1).2, ?_⟩
      (fun V hV hle => (zilberPredim_round3_iff_round4 _ V le_top).1 (hpred V hV hle))
    rw [hE1]
    exact hπ
  rw [hy0] at hE0
  rw [hy1] at hE1
  rw [hy2] at hE2
  rw [hy3] at hE3
  rw [hy4] at hE4
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, E, i_K, π_K, ℓ, w₂, w₃,
    h0, hadd, hsurj, hi, hπ, hE0, hE1, hE2, hE3, hE4, hker, fullSuite_of_satisfiesAIL hadd hAIL⟩

/-- **R4.1b barrier, full suite.** For every non-integer rational `r > 1` and `N ≥ 2` there is a
countable algebraically closed char-0 exponential field with kernel `τ ℤ` (`τ` transcendental)
and `^4_λ r = N` (`E λ = r`, `E (r λ) = β`, `E (β λ) = γ`, `E (γ λ) = N`, `β` algebraic
irrational, `γ` transcendental) satisfying (AIL), (HL), (GS), (Baker), (4E), (5E) and (6E). -/
theorem r4_1b_barrier_full_transcendence_suite :
    ∀ r : ℚ, 1 < r → (¬ ∃ m : ℤ, r = (m : ℚ)) → ∀ N : ℤ, 2 ≤ N →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      Transcendental ℚ τ ∧ IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧ Transcendental ℚ γ ∧
      ((E lam : Kˣ) : K) = (r : K) ∧ ((E ((r : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      SatisfiesAIL K E ∧ SatisfiesHermiteLindemann K E ∧ SatisfiesGelfondSchneider K E ∧
      SatisfiesBaker K E ∧ SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧
      SatisfiesSixExp K E := by
  intro r hr hnint N hN
  obtain ⟨K, _, _, _, _, E, τ, lam, β, γ, T_r, t, h0, hadd, hsurj, hτ, hβ, hβirr, hγ, _, ht1, _,
    hE1, hE2, hE3, hE4, _, _, hker, hpred⟩ := PiTower.FrozenRound4.frozen_R4_1b r hr hnint N hN
  have hAIL : SatisfiesAIL K E := by
    refine satisfiesAIL_of_predim_avoiding_subspace E h0 hadd T_r ⟨t 1, (t 1).2, ?_⟩ hpred
    rw [ht1, hE3]
    exact hγ
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, E, τ, lam, β, γ,
    h0, hadd, hsurj, hτ, hβ, hβirr, hγ, hE1, hE2, hE3, hE4, hker,
    fullSuite_of_satisfiesAIL hadd hAIL⟩

/-! ## Section 6: O3 hypothesis-necessity witnesses -/

/-- The transcendental anchor cannot be dropped from the master lemma. On `(ℚ, E = 1)` with
`D₀ = ⊤`, the predimension hypothesis holds non-vacuously (the only `V` with `¬ ⊤ ≤ V` is `⊥`,
where `0 ≤ trdeg`), no `E d₀` is transcendental, and (AIL) fails at `![1]`. -/
theorem o3_transcendental_anchor_necessary :
    ∃ (E : ℚ → ℚˣ) (D₀ : Submodule ℚ ℚ),
      E 0 = 1 ∧ (∀ a b : ℚ, E (a + b) = E a * E b) ∧
      (¬ ∃ d₀ ∈ D₀, Transcendental ℚ ((E d₀ : ℚˣ) : ℚ)) ∧
      (∃ V : Submodule ℚ ℚ, FiniteDimensional ℚ V ∧ ¬ D₀ ≤ V) ∧
      (∀ V : Submodule ℚ ℚ, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
        ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top) ∧
      ¬ SatisfiesAIL ℚ E := by
  refine ⟨fun _ => 1, ⊤, rfl, fun _ _ => (mul_one 1).symm, ?_, ?_, ?_, ?_⟩
  · rintro ⟨d₀, _, htr⟩
    exact htr (by simpa using isAlgebraic_one)
  · refine ⟨⊥, inferInstance, ?_⟩
    intro hle
    have h1 : (1 : ℚ) ∈ (⊥ : Submodule ℚ ℚ) := hle Submodule.mem_top
    simp at h1
  · intro V _ hV
    have hVbot : V = ⊥ := by
      by_contra hne
      obtain ⟨v, hvV, hv0⟩ := (Submodule.ne_bot_iff V).1 hne
      apply hV
      intro z _
      have hz : z = (z / v) • v := by rw [smul_eq_mul, div_mul_cancel₀ _ hv0]
      rw [hz]
      exact V.smul_mem _ hvV
    subst hVbot
    show Module.rank ℚ ↥(⊥ : Submodule ℚ ℚ) ≤ _
    rw [rank_bot]
    exact zero_le
  · intro h
    have hli : LinearIndependent ℚ ![(1 : ℚ)] :=
      linearIndependent_unique_iff.2 (by simp)
    have hai := h ![(1 : ℚ)] hli (fun _ => by simpa using isAlgebraic_one)
    exact hai.transcendental 0 (by simpa using isAlgebraic_one)

/-- Height 1 is excluded by transcendence of `π_K` alone: `π_K ≠ N` for every integer `N`,
in any char-0 field. Height 4 is not excluded (`t4_2_barrier_full_transcendence_suite`). -/
theorem o3_barrier_fails_at_height_1 (F : Type) [Field F] [CharZero F] (π_K : F)
    (hπ : Transcendental ℚ π_K) : ∀ N : ℤ, π_K ≠ (N : F) := by
  intro N hN
  exact hπ (by rw [hN]; exact isAlgebraic_intCast N)

end PiTower.BarrierModelsSatisfyAil
