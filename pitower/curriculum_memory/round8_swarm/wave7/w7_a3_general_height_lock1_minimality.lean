import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import PiTower.Verified.AsymmetricGelfondAndBarrierLw
import PiTower.Verified.BarrierModelsSatisfyAil
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.CoupledComplexTowerRank4
import PiTower.Verified.Defs
import PiTower.Verified.ExponentialFieldBarrier
import PiTower.Verified.FrozenRound4
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.HeightUniformBarrierAndNivenExp
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.PiTranscendental
import PiTower.Verified.RationalTowerBarrier
import PiTower.Verified.RationalTowers
import PiTower.Verified.SchanuelImpliesTet4

/-!
# Round 8 Wave 7 (`w7_a3_general_height_lock1_minimality`): Universal General-Height Lock-1 Schanuel Rank-Minimality Theorems

Formalizes two universal Lock-1 Schanuel rank-minimality theorems across all heights, together with
concrete height specializations and O3 controls:

1. **Universal `^h π = N` Lock-1 Minimality (`∀ h ≥ 2`, exact rank `n = h + 1`):**
   - Defines `eulerPiTowerTuple` and `IsEulerPiTower` encoding `E (i_K * π_K) = -1`, `E ℓ_K = π_K`,
     `t_1 = π_K`, `E (t_j * ℓ_K) = t_{j+1}` (`1 ≤ j < h`), and `t_h = N` in an exponential field
     `(K, E)`.
   - **Positive side (`n = h + 1`):** `schanuelAt_eulerPiTower_implies_transcendental` and
     `schanuelAt_eulerPiTower_not_rat_and_ne_int` show that `ExpFieldSchanuelAt K E` on the
     `(h + 1)`-tuple `(i_K * π_K, ℓ_K, t_1 * ℓ_K, ..., t_{h-1} * ℓ_K)` forces `t_h` transcendental
     (so `t_h ∉ ℚ` and `t_h ≠ N`). On `(ℂ, exp)`, `ComplexSchanuelProp (h + 1)` forces
     `Transcendental ℚ (tetration Real.pi h)`.
   - **Barrier side (`n = h` insufficient):** `universal_pi_tower_cyclic_barrier` constructs for
     every `h ≥ 2` and `N ≥ 2` a countable algebraically closed char-0 exponential field `(K, E)`
     with surjective `E`, cyclic kernel `τ ℤ` (`τ = 2 * i_K * π_K`), `ExpFieldSchanuelLe K E h`,
     `SatisfiesStrongFourExpFull K E`, `4E`, `5E`, `6E`, `AIL`, `GS`, `Baker`, `HL`, `LW`, and
     defect-1 Schanuel, realizing `^h π_K = N` with a `ℚ`-LI `(h + 1)`-tuple of `trdeg = h`
     (defect `-1`). Specializes to `h = 2, 3, 4, 5`.

2. **Universal `^h r = N` (`r ∈ ℚ_{>1}`, `r ∉ ℤ`) Lock-1 Minimality (`∀ h ≥ 4`, exact rank `n = h - 1`):**
   - Defines `ratTowerTuple` and `IsRationalTower` encoding `E ℓ_K = r`, `t_1 = r`,
     `E (r * ℓ_K) = t_2` (`t_2` algebraic irrational), `E (t_j * ℓ_K) = t_{j+1}` (`2 ≤ j < h`),
     and `t_h = N` via the `(h - 1)`-tuple `(ℓ_K, t_2 * ℓ_K, ..., t_{h-1} * ℓ_K)`.
   - **Positive side (`n = h - 1`):** `schanuelAt_rationalTower_implies_transcendental` and
     `schanuelLe_refutes_rationalTower` prove that `ExpFieldSchanuelLe K E (h - 1)` forces
     linear independence and transcendence of `t_h`; on `(ℝ, exp)`, `RealSchanuelProp (h - 1)`
     forces `Transcendental ℚ (tetration (r : ℝ) h)`.
   - **Barrier side (`n = h - 2` insufficient):** `universal_rational_tower_cyclic_barrier`
     constructs for every `h ≥ 4`, non-integer rational `r > 1`, and `N ≥ 2` a countable
     algebraically closed char-0 exponential field `(K, E)` with surjective `E`, cyclic kernel
     `τ ℤ`, `ExpFieldSchanuelLe K E (h - 2)`, `Strong4EFull`, `4E`, `5E`, `6E`, `AIL`, `GS`,
     `Baker`, `HL`, `LW`, and defect-1 Schanuel, realizing `^h r = N` with `trdeg = h - 2`
     (defect `-1` at rank `h - 1`). Specializes to `h = 4, 5, 6` and contrasts with `h = 2, 3`
     (unconditional `n = 0` on `ℝ`, and `GS` in abstract exponential fields).

3. **O3 Controls:** `h = 1` (`^1 π = π ≠ N`) unconditional (`n = 0`) and HL/`n = 1` refutation,
   exact defect `-1` verification at critical rank `h + 1` (resp. `h - 1`), and integer-base
   collapse at `r = 2`.
-/

namespace PiTower.Staging.W7A3GeneralHeightLock1

open scoped Cardinal Polynomial Matrix
open PiTower.FrozenRound4
open PiTower.ExponentialFieldBarrier
open PiTower.BarrierModelsSatisfyAil
open PiTower.AsymmetricGelfondAndBarrierLw
open PiTower.BarrierSchanuelDefectAndEulerGs
open PiTower.RationalTowerBarrier
open PiTower.HeightUniformBarrierAndNivenExp
open PiTower.MoonshotFourExpAndTowerReductions

/-! ## Section 1: Abstract Schanuel Predicates & Shared Helpers -/

/-- Pointwise zero-defect Schanuel property over `ℚ` on a single tuple `lam : Fin n → K`. -/
def ExpFieldSchanuelAt (K : Type) [Field K] [CharZero K] (E : K → Kˣ)
    {n : ℕ} (lam : Fin n → K) : Prop :=
  LinearIndependent ℚ lam →
    (n : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K))))

/-- Zero-defect Schanuel over `ℚ` for all tuples of fixed size `n`. -/
def ExpFieldSchanuelProp (K : Type) [Field K] [CharZero K] (E : K → Kˣ) (n : ℕ) : Prop :=
  ∀ lam : Fin n → K, ExpFieldSchanuelAt K E lam

/-- Zero-defect Schanuel over `ℚ` for all tuples of size `n ≤ k`. -/
def ExpFieldSchanuelLe (K : Type) [Field K] [CharZero K] (E : K → Kˣ) (k : ℕ) : Prop :=
  ∀ (n : ℕ), n ≤ k → ∀ (lam : Fin n → K), ExpFieldSchanuelAt K E lam

/-- Monotonicity of `ExpFieldSchanuelLe` in the rank bound `k`. -/
theorem expFieldSchanuelLe_antitone {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    {m k : ℕ} (hmk : m ≤ k) (h : ExpFieldSchanuelLe K E k) : ExpFieldSchanuelLe K E m :=
  fun n hnm => h n (hnm.trans hmk)

/-- Extract `ExpFieldSchanuelAt` at any size `n ≤ k` from `ExpFieldSchanuelLe K E k`. -/
theorem expFieldSchanuelAt_of_le {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    {k n : ℕ} (hnk : n ≤ k) (h : ExpFieldSchanuelLe K E k) (lam : Fin n → K) :
    ExpFieldSchanuelAt K E lam :=
  h n hnk lam

/-- Bridge from `SatisfiesSchanuelPredimUpTo K E k` to `ExpFieldSchanuelLe K E k`. -/
theorem expFieldSchanuelLe_of_predimUpTo {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b) {k : ℕ}
    (hup : SatisfiesSchanuelPredimUpTo K E k) :
    ExpFieldSchanuelLe K E k :=
  schanuelTuple_of_predimUpTo h0 hadd hup

/-- If `m ≤ trdeg ℚ (adjoin ℚ (range g))` for `g : Fin m → K`, then `g` is algebraically
independent over `ℚ`. -/
private theorem algIndep_of_le_trdeg_adjoin {K : Type} [Field K] [CharZero K] {m : ℕ}
    {g : Fin m → K}
    (hle : (m : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range g))) :
    AlgebraicIndependent ℚ g := by
  let G := IntermediateField.adjoin ℚ (Set.range g)
  let fL : Set.range g → G := fun x => ⟨x.1, IntermediateField.subset_adjoin ℚ _ x.2⟩
  let gG : Fin m → G := fun i => ⟨g i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hrange : Set.range gG = Set.range fL := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨g i, ⟨i, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨_, ⟨i, rfl⟩⟩, rfl⟩
      exact ⟨i, rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range gG)) G := by
    rw [hrange]
    exact isAlgebraic_algebraAdjoin_intermediateField (Set.range g)
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ gG
    (by rw [Cardinal.mk_fin]; exact hle)
  exact hb.1.map' (f := G.val) Subtype.val_injective

/-- Under defect-1 Schanuel and an upper bound `trdeg ≤ d` on a `ℚ`-LI `(d + 1)`-tuple, the
transcendence degree equals `d` exactly, `ExpFieldSchanuelAt` fails on the tuple, and
`ExpFieldSchanuelLe K E (d + 1)` fails. -/
private theorem exact_trdeg_of_defect_one_and_le {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    {d : ℕ} (hD1 : SatisfiesSchanuelDefect K E 1) {u : Fin (d + 1) → K}
    (hli : LinearIndependent ℚ u)
    (hle : Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range u ∪ Set.range (fun i => ((E (u i) : Kˣ) : K)))) ≤ (d : Cardinal)) :
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range u ∪ Set.range (fun i => ((E (u i) : Kˣ) : K)))) = (d : Cardinal) ∧
      ¬ ExpFieldSchanuelAt K E u ∧ ¬ ExpFieldSchanuelLe K E (d + 1) := by
  have hge := hD1 (d + 1) u hli
  rw [trdeg_adjoin_algCl_eq] at hge
  set T := Algebra.trdeg ℚ
    (IntermediateField.adjoin ℚ
      (Set.range u ∪ Set.range (fun i => ((E (u i) : Kˣ) : K))))
  have hlt : T < Cardinal.aleph0 := hle.trans_lt (Cardinal.natCast_lt_aleph0 (n := d))
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
  rw [hm] at hge hle
  have hm_le : m ≤ d := by exact_mod_cast hle
  have hd_le : d + 1 ≤ m + 1 := by exact_mod_cast hge
  have hmeq : m = d := by omega
  have hTeq : T = (d : Cardinal) := hm.trans (by rw [hmeq])
  have hnotAt : ¬ ExpFieldSchanuelAt K E u := by
    intro hAt
    have h1 := hAt hli
    change ((d + 1 : ℕ) : Cardinal) ≤ T at h1
    rw [hTeq] at h1
    have h2 : d + 1 ≤ d := by exact_mod_cast h1
    omega
  refine ⟨hTeq, hnotAt, fun hLe => hnotAt (hLe (d + 1) le_rfl u)⟩

private theorem finset_sum_finsupp_apply {α : Type*} {nv : ℕ} (S : Finset α)
    (f : α → Fin nv →₀ ℕ) (s : Fin nv) :
    (∑ r ∈ S, f r) s = ∑ r ∈ S, f r s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert r T hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr, Finsupp.add_apply, ih]

private noncomputable def expFinsupp {nv : ℕ} (e : Fin nv → ℕ) : Fin nv →₀ ℕ :=
  ∑ r : Fin nv, Finsupp.single r (e r)

private theorem expFinsupp_apply {nv : ℕ} (e : Fin nv → ℕ) (s : Fin nv) :
    expFinsupp e s = e s := by
  unfold expFinsupp
  rw [finset_sum_finsupp_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_eq_single s]
  · simp
  · intro r _ hrs
    simp [hrs]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

private theorem expFinsupp_zero {nv : ℕ} :
    expFinsupp (fun _ : Fin nv => (0 : ℕ)) = 0 := by
  ext s
  simp [expFinsupp_apply]

private theorem expFinsupp_update {nv : ℕ} (S : Finset (Fin nv)) (e : Fin nv → ℕ) :
    (∑ r ∈ S, Finsupp.single r (e r)) =
      expFinsupp (fun r => if r ∈ S then e r else 0) := by
  ext s
  rw [expFinsupp_apply, finset_sum_finsupp_apply]
  simp only [Finsupp.single_apply]
  by_cases hs : s ∈ S
  · rw [Finset.sum_eq_single s]
    · simp [hs]
    · intro r _ hrs
      simp [hrs]
    · intro hnot
      exact absurd hs hnot
  · simp only [hs, ↓reduceIte]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrs : r ≠ s := fun h => hs (h ▸ hr)
    simp [hrs]

private theorem mvPoly_C_mul_prod_X_pow {B : Type*} [CommRing B] {nv : ℕ}
    (b : B) (e : Fin nv → ℕ) :
    MvPolynomial.C b * (∏ r : Fin nv, (MvPolynomial.X r : MvPolynomial (Fin nv) B) ^ (e r)) =
      MvPolynomial.monomial (expFinsupp e) b := by
  have hS : ∀ S : Finset (Fin nv),
      MvPolynomial.C b * (∏ r ∈ S, (MvPolynomial.X r : MvPolynomial (Fin nv) B) ^ (e r)) =
        MvPolynomial.monomial (∑ r ∈ S, Finsupp.single r (e r)) b := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp [MvPolynomial.monomial_zero']
    | insert r T hr ih =>
      rw [Finset.prod_insert hr, mul_comm (MvPolynomial.X r ^ e r), ← mul_assoc, ih,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
        Finset.sum_insert hr, add_comm (Finsupp.single r _)]
  simpa [expFinsupp] using hS Finset.univ

/-- Exponent-vanishing helper over `algCl ⊥`: if `c ∈ algCl ⊥ \ {0}` and
`c * ∏ r, gen r ^ a r = 1` for `gen` algebraically independent over `algCl ⊥`, then every
exponent `a r` vanishes and `c = 1`. -/
private theorem zpow_eq_zero_of_algIndep {nv : ℕ} {gen : Fin nv → ℂ}
    (hgen : AlgebraicIndependent ↥(algCl (⊥ : IntermediateField ℚ ℂ)) gen)
    {c : ℂ} (hc_mem : c ∈ algCl (⊥ : IntermediateField ℚ ℂ)) (hc_ne : c ≠ 0)
    {a : Fin nv → ℤ} (hprod : c * (∏ r : Fin nv, gen r ^ (a r)) = 1) :
    (∀ r : Fin nv, a r = 0) ∧ c = 1 := by
  have hgen_ne : ∀ r : Fin nv, gen r ≠ 0 := by
    intro r h0
    exact hgen.transcendental r (by rw [h0]; exact isAlgebraic_zero)
  let p : Fin nv → ℕ := fun r => (a r).toNat
  let n : Fin nv → ℕ := fun r => (-(a r)).toNat
  have ha_split : ∀ r : Fin nv, a r = (p r : ℤ) - (n r : ℤ) := by
    intro r; dsimp only [p, n]; omega
  have hrew : ∏ r : Fin nv, gen r ^ (a r) =
      (∏ r : Fin nv, gen r ^ (p r)) / (∏ r : Fin nv, gen r ^ (n r)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [ha_split r, zpow_sub₀ (hgen_ne r), zpow_natCast, zpow_natCast]
  have hn_ne : (∏ r : Fin nv, gen r ^ (n r)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (hgen_ne r)
  have hclear : c * (∏ r : Fin nv, gen r ^ (p r)) = ∏ r : Fin nv, gen r ^ (n r) := by
    rw [hrew, mul_div_assoc'] at hprod
    exact (div_eq_one_iff_eq hn_ne).mp hprod
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  let cB : ↥B₀ := ⟨c, hc_mem⟩
  let P_eq : MvPolynomial (Fin nv) ↥B₀ :=
    MvPolynomial.monomial (expFinsupp p) cB - MvPolynomial.monomial (expFinsupp n) 1
  have hP_eval : MvPolynomial.aeval gen P_eq = 0 := by
    rw [map_sub, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
    have hmp : ∀ e : Fin nv → ℕ,
        ((expFinsupp e).prod fun r k => gen r ^ k) = ∏ r : Fin nv, gen r ^ (e r) := by
      intro e
      have h1 := congrArg (MvPolynomial.aeval gen) (mvPoly_C_mul_prod_X_pow (1 : ↥B₀) e)
      simpa [map_mul, map_one, map_prod, map_pow, MvPolynomial.aeval_X,
        MvPolynomial.aeval_monomial] using h1.symm
    rw [hmp p, hmp n]
    change c * (∏ r : Fin nv, gen r ^ (p r)) - 1 * (∏ r : Fin nv, gen r ^ (n r)) = 0
    rw [one_mul, hclear, sub_self]
  have hP0 : P_eq = 0 := (algebraicIndependent_iff.mp hgen) P_eq hP_eval
  have hexp_eq : expFinsupp p = expFinsupp n := by
    by_contra hne
    have hc := congrArg (fun f : MvPolynomial (Fin nv) ↥B₀ => f.coeff (expFinsupp p)) hP0
    simp only [P_eq, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.sub_apply,
      Finsupp.zero_apply, MvPolynomial.coeff_monomial, ↓reduceIte, Ne.symm hne, sub_zero] at hc
    exact hc_ne (congrArg Subtype.val hc)
  have ha0 : ∀ r : Fin nv, a r = 0 := by
    intro r
    have hpr : p r = n r := by
      have h1 := congrArg (fun f : Fin nv →₀ ℕ => f r) hexp_eq
      simpa [expFinsupp_apply] using h1
    have hs := ha_split r
    omega
  refine ⟨ha0, ?_⟩
  have hprod1 : (∏ r : Fin nv, gen r ^ (a r)) = 1 :=
    Finset.prod_eq_one fun r _ => by rw [ha0 r, zpow_zero]
  rwa [hprod1, mul_one] at hprod

/-! ## Section 2: Universal `^h π = N` Lock-1 Minimality (`∀ h ≥ 2`, Exact Rank `n = h + 1`) -/

/-- The `(h + 1)`-tuple `(i_K * π_K, ℓ_K, t_1 * ℓ_K, ..., t_{h-1} * ℓ_K)` associated with an
`h`-height Euler tetration tower `t : Fin h → K` (0-indexed: `t ⟨0, _⟩ = t_1 = π_K`, ...,
`t ⟨h - 1, _⟩ = t_h`). -/
def eulerPiTowerTuple {K : Type*} [Mul K] [Zero K] (i_K π_K ℓ_K : K) {h : ℕ}
    (t : Fin h → K) (k : Fin (h + 1)) : K :=
  if _hk0 : k.val = 0 then i_K * π_K
  else if _hk1 : k.val = 1 then ℓ_K
  else t ⟨k.val - 2, by omega⟩ * ℓ_K

/-- Abstract `h`-height Euler-tetration relation in an exponential field `(K, E)`:
`i_K^2 = -1`, `E (i_K * π_K) = -1`, `E ℓ_K = π_K`, `t_1 = π_K`, and `E (t_j * ℓ_K) = t_{j+1}`
for `1 ≤ j < h`. -/
structure IsEulerPiTower {K : Type} [Field K] (E : K → Kˣ)
    (i_K π_K ℓ_K : K) (h : ℕ) (hh : 1 ≤ h) (t : Fin h → K) : Prop where
  hi_sq : i_K ^ 2 = -1
  hEiπ : ((E (i_K * π_K) : Kˣ) : K) = -1
  hEℓ : ((E ℓ_K : Kˣ) : K) = π_K
  ht_zero : t ⟨0, hh⟩ = π_K
  ht_step : ∀ (j : ℕ) (hj : j + 1 < h), ((E (t ⟨j, by omega⟩ * ℓ_K) : Kˣ) : K) = t ⟨j + 1, hj⟩

/-- **Upper transcendence-degree bound for `^h π_K` under `t_h ∈ ℚ̄`:**
If `t ⟨h - 1, _⟩` is algebraic over `ℚ`, then the `2(h + 1)` coordinates of
`eulerPiTowerTuple i_K π_K ℓ_K t` and its exponentials are all algebraic over the `h` elements
`(ℓ_K, t_1, ..., t_{h-1})`, giving `trdeg_ℚ ≤ h`. -/
theorem eulerPiTower_trdeg_le_of_top_isAlgebraic {K : Type} [Field K] [CharZero K]
    {E : K → Kˣ} {i_K π_K ℓ_K : K} {h : ℕ} (hh : 2 ≤ h) {t : Fin h → K}
    (htow : IsEulerPiTower E i_K π_K ℓ_K h (by omega) t)
    (halg : IsAlgebraic ℚ (t ⟨h - 1, by omega⟩)) :
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range (eulerPiTowerTuple i_K π_K ℓ_K t) ∪
            Set.range (fun k => ((E (eulerPiTowerTuple i_K π_K ℓ_K t k) : Kˣ) : K)))) ≤
      (h : Cardinal) := by
  let u : Fin (h + 1) → K := eulerPiTowerTuple i_K π_K ℓ_K t
  let g : Fin h → K := fun j =>
    if hj0 : j.val = 0 then ℓ_K else t ⟨j.val - 1, by omega⟩
  let G : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g)
  have hg_mem : ∀ j : Fin h, g j ∈ G := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hℓ_G : ℓ_K ∈ G := by
    have h0 : g ⟨0, by omega⟩ = ℓ_K := by simp [g]
    rw [← h0]
    exact hg_mem ⟨0, by omega⟩
  have ht_G : ∀ (j : ℕ) (hj : j + 1 < h), t ⟨j, by omega⟩ ∈ G := by
    intro j hj
    have hval : g ⟨j + 1, hj⟩ = t ⟨j, by omega⟩ := by simp [g]
    rw [← hval]
    exact hg_mem ⟨j + 1, hj⟩
  have hπ_G : π_K ∈ G := by
    rw [← htow.ht_zero]
    exact ht_G 0 (by omega)
  have hi_alg : IsAlgebraic ↥G i_K := by
    have hiQ : IsAlgebraic ℚ i_K := IsAlgebraic.of_pow (n := 2) two_pos
      (by rw [htow.hi_sq]; exact isAlgebraic_one.neg)
    exact hiQ.tower_top ↥G
  have hmemAlg : ∀ z ∈ G, IsAlgebraic ↥G z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨z, hz⟩
  have halg_all : ∀ x ∈ Set.range u ∪ Set.range (fun k => ((E (u k) : Kˣ) : K)),
      IsAlgebraic ↥G x := by
    rintro x (⟨⟨k, hk⟩, rfl⟩ | ⟨⟨k, hk⟩, rfl⟩)
    · dsimp only [u, eulerPiTowerTuple]
      split_ifs with hk0 hk1
      · exact hi_alg.mul (hmemAlg _ hπ_G)
      · exact hmemAlg _ hℓ_G
      · have hlt : k - 2 + 1 < h := by omega
        exact hmemAlg _ (G.mul_mem (ht_G (k - 2) hlt) hℓ_G)
    · change IsAlgebraic ↥G ((E (u ⟨k, hk⟩) : Kˣ) : K)
      dsimp only [u, eulerPiTowerTuple]
      split_ifs with hk0 hk1
      · rw [htow.hEiπ]
        exact hmemAlg _ (G.neg_mem G.one_mem)
      · rw [htow.hEℓ]
        exact hmemAlg _ hπ_G
      · have hk1_lt : (k - 2) + 1 < h := by omega
        rw [htow.ht_step (k - 2) hk1_lt]
        by_cases htop : (k - 2) + 1 = h - 1
        · have hidx : (⟨(k - 2) + 1, hk1_lt⟩ : Fin h) = ⟨h - 1, by omega⟩ :=
            Fin.ext htop
          rw [hidx]
          exact halg.tower_top ↥G
        · have hk2_lt : ((k - 2) + 1) + 1 < h := by omega
          exact hmemAlg _ (ht_G ((k - 2) + 1) hk2_lt)
  exact (trdeg_adjoin_le_of_forall_isAlgebraic G halg_all).trans
    ((trdeg_adjoin_le_card (K := ℚ) (E := K) (Set.range g)).trans
      (by simpa using Cardinal.mk_range_le (f := g)))

/-- **Universal Positive Side (`n = h + 1` suffices for `^h π`):**
If `ExpFieldSchanuelAt K E` holds on the `ℚ`-LI `(h + 1)`-tuple `eulerPiTowerTuple i_K π_K ℓ_K t`,
then `t_h` is transcendental over `ℚ`. -/
theorem schanuelAt_eulerPiTower_implies_transcendental {K : Type} [Field K] [CharZero K]
    {E : K → Kˣ} {i_K π_K ℓ_K : K} {h : ℕ} (hh : 2 ≤ h) {t : Fin h → K}
    (htow : IsEulerPiTower E i_K π_K ℓ_K h (by omega) t)
    (hli : LinearIndependent ℚ (eulerPiTowerTuple i_K π_K ℓ_K t))
    (hS : ExpFieldSchanuelAt K E (eulerPiTowerTuple i_K π_K ℓ_K t)) :
    Transcendental ℚ (t ⟨h - 1, by omega⟩) := by
  intro halg
  have hge := hS hli
  have hle := eulerPiTower_trdeg_le_of_top_isAlgebraic hh htow halg
  have hbad : h + 1 ≤ h := by exact_mod_cast (hge.trans hle)
  omega

/-- **Corollary (`t_h ∉ ℚ` and `t_h ≠ N`):**
Under `ExpFieldSchanuelAt K E (eulerPiTowerTuple i_K π_K ℓ_K t)` with `LinearIndependent ℚ`,
`t_h` cannot be rational or any integer `N`. -/
theorem schanuelAt_eulerPiTower_not_rat_and_ne_int {K : Type} [Field K] [CharZero K]
    {E : K → Kˣ} {i_K π_K ℓ_K : K} {h : ℕ} (hh : 2 ≤ h) {t : Fin h → K}
    (htow : IsEulerPiTower E i_K π_K ℓ_K h (by omega) t)
    (hli : LinearIndependent ℚ (eulerPiTowerTuple i_K π_K ℓ_K t))
    (hS : ExpFieldSchanuelAt K E (eulerPiTowerTuple i_K π_K ℓ_K t)) :
    (¬ ∃ q : ℚ, t ⟨h - 1, by omega⟩ = (q : K)) ∧
      (∀ N : ℤ, t ⟨h - 1, by omega⟩ ≠ (N : K)) := by
  have htr := schanuelAt_eulerPiTower_implies_transcendental hh htow hli hS
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    apply htr
    rw [hq]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) q)
  · intro N hN
    apply htr
    rw [hN]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (N : ℚ))

/-- Helper: inductive `AlgebraicIndependent ℚ (piTowerFamily k)` for `1 ≤ k ≤ M` under
`ComplexSchanuelProp (M + 1)`. -/
private theorem complexSchanuelLe_implies_algIndep_piTowerFamily {M : ℕ}
    (hS : ∀ n ≤ M + 1, ComplexSchanuelProp n) :
    ∀ k : ℕ, 1 ≤ k → k ≤ M → AlgebraicIndependent ℚ (PiTower.piTowerFamily k)
  | 0, hk, _ => absurd hk (by decide)
  | 1, _, hkM => by
    have hlin : LinearIndependent ℚ (PiTower.piSchanuelExponents 1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : (g 0 : ℂ) * (Complex.I * (Real.pi : ℂ)) +
          (g 1 : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) = 0 := by
        simpa [Fin.sum_univ_two, PiTower.piSchanuelExponents, Rat.smul_def] using hg
      have him := congrArg Complex.im hsum
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im, zero_mul, add_zero, mul_zero,
        one_mul, Complex.zero_im] at him
      have hg0 : g 0 = 0 := by
        have : ((g 0 : ℝ) * Real.pi) = 0 := by linarith
        exact_mod_cast (mul_eq_zero.mp this).resolve_right Real.pi_ne_zero
      have hre := congrArg Complex.re hsum
      simp only [hg0, Rat.cast_zero, zero_mul, zero_add, Complex.mul_re, Complex.ratCast_re,
        Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.zero_re] at hre
      have hg1 : g 1 = 0 := by
        exact_mod_cast (mul_eq_zero.mp hre).resolve_right PiTower.log_pi_ne_zero
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
    have htr := hS 2 (by omega) (PiTower.piSchanuelExponents 1) hlin
    have hmono : Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range (PiTower.piSchanuelExponents 1) ∪
            Set.range (Complex.exp ∘ PiTower.piSchanuelExponents 1))) ≤
        Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ (insert Complex.I (Set.range (PiTower.piTowerFamily 1)))) :=
      trdeg_le_of_injective
        (IntermediateField.inclusion (PiTower.schanuelField_le_adjoin_I_piTowerFamily 1 le_rfl))
        (IntermediateField.inclusion_injective _)
    have hle : ((2 : ℕ) : Cardinal) ≤
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (PiTower.piTowerFamily 1))) :=
      htr.trans (hmono.trans (PiTower.trdeg_adjoin_insert_I_le _))
    exact PiTower.algIndep_of_card_le_trdeg_adjoin (PiTower.piTowerFamily 1) hle
  | k + 2, _, hkM => by
    have ih : AlgebraicIndependent ℚ (PiTower.piTowerFamily (k + 1)) :=
      complexSchanuelLe_implies_algIndep_piTowerFamily hS (k + 1) (Nat.succ_pos k) (by omega)
    have hlin : LinearIndependent ℚ (PiTower.piSchanuelExponents (k + 2)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : (g 0 : ℂ) * (Complex.I * (Real.pi : ℂ)) +
          (∑ j : Fin (k + 2), (g j.succ : ℂ) * ((PiTower.tetration Real.pi j.1 : ℝ) : ℂ)) *
            ((Real.log Real.pi : ℝ) : ℂ) = 0 := by
        rw [Fin.sum_univ_succ] at hg
        simp only [PiTower.piSchanuelExponents_zero, PiTower.piSchanuelExponents_succ,
          Rat.smul_def] at hg
        rw [Finset.sum_mul]
        simpa [mul_assoc] using hg
      have hreal_sum_im :
          ((∑ j : Fin (k + 2), (g j.succ : ℂ) * ((PiTower.tetration Real.pi j.1 : ℝ) : ℂ)) *
            ((Real.log Real.pi : ℝ) : ℂ)).im = 0 := by
        have hcast :
            (∑ j : Fin (k + 2), (g j.succ : ℂ) * ((PiTower.tetration Real.pi j.1 : ℝ) : ℂ)) *
              ((Real.log Real.pi : ℝ) : ℂ) =
              (((∑ j : Fin (k + 2), (g j.succ : ℝ) * PiTower.tetration Real.pi j.1) *
                Real.log Real.pi : ℝ) : ℂ) := by
          push_cast
          rfl
        rw [hcast, Complex.ofReal_im]
      have him0 : ((g 0 : ℂ) * (Complex.I * (Real.pi : ℂ))).im = (g 0 : ℝ) * Real.pi := by
        have hrat : (g 0 : ℂ) = (((g 0 : ℚ) : ℝ) : ℂ) := by norm_cast
        rw [hrat]
        simp [Complex.mul_im]
      have him := congrArg Complex.im hsum
      rw [Complex.add_im, hreal_sum_im, add_zero, Complex.zero_im, him0] at him
      have hg0 : g 0 = 0 := by
        exact_mod_cast (mul_eq_zero.mp him).resolve_right Real.pi_ne_zero
      rw [hg0, Rat.cast_zero, zero_mul, zero_add] at hsum
      have hlin_tet :
          ∑ j : Fin (k + 2), (g j.succ : ℂ) * ((PiTower.tetration Real.pi j.1 : ℝ) : ℂ) = 0 :=
        (mul_eq_zero.mp hsum).resolve_right (Complex.ofReal_ne_zero.mpr PiTower.log_pi_ne_zero)
      rw [Fin.sum_univ_succ] at hlin_tet
      simp only [Fin.val_zero, PiTower.tetration_zero, Complex.ofReal_one, mul_one,
        Fin.val_succ] at hlin_tet
      let P : MvPolynomial (Fin (k + 2)) ℚ :=
        MvPolynomial.C (g (Fin.succ 0)) +
          ∑ m : Fin (k + 1), MvPolynomial.C (g m.succ.succ) * MvPolynomial.X m.succ
      have hP_eval : MvPolynomial.aeval (PiTower.piTowerFamily (k + 1)) P = 0 := by
        simp only [P, map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
        have hterm : ∀ m : Fin (k + 1),
            (algebraMap ℚ ℂ (g m.succ.succ)) * PiTower.piTowerFamily (k + 1) m.succ =
              (g m.succ.succ : ℂ) * ((PiTower.tetration Real.pi (m.1 + 1) : ℝ) : ℂ) :=
          fun _ => rfl
        simp_rw [hterm]
        simpa [eq_ratCast] using hlin_tet
      have hP_zero : P = 0 := (algebraicIndependent_iff.mp ih) P hP_eval
      intro i
      refine Fin.cases hg0 ?_ i
      intro j
      refine Fin.cases ?_ ?_ j
      · have hc0 := congrArg (fun p : MvPolynomial (Fin (k + 2)) ℚ => p.coeff 0) hP_zero
        simp only [P, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_C, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
        have hsum0 : ∑ m : Fin (k + 1),
            (MvPolynomial.C (g m.succ.succ) * MvPolynomial.X m.succ).coeff 0 = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        rw [hsum0, add_zero] at hc0
        exact hc0
      · intro m
        have hcm := congrArg
          (fun p : MvPolynomial (Fin (k + 2)) ℚ => p.coeff (Finsupp.single m.succ 1)) hP_zero
        simp only [P, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_C, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcm
        have hne0 : (0 : Fin (k + 2) →₀ ℕ) ≠ Finsupp.single m.succ 1 := by
          intro heq
          have := congrArg (fun f : Fin (k + 2) →₀ ℕ => f m.succ) heq
          simp at this
        rw [ite_eq_right hne0, zero_add] at hcm
        rw [Finset.sum_eq_single m] at hcm
        · simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] using hcm
        · intro r _ hrm
          have hne : Finsupp.single r.succ (1 : ℕ) ≠ Finsupp.single m.succ 1 := by
            intro heq
            have h1 := congrArg (fun f : Fin (k + 2) →₀ ℕ => f r.succ) heq
            simp [Fin.succ_inj, hrm] at h1
          simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]
        · intro hnot
          exact absurd (Finset.mem_univ m) hnot
    have htr := hS (k + 3) (by omega) (PiTower.piSchanuelExponents (k + 2)) hlin
    have hmono : Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range (PiTower.piSchanuelExponents (k + 2)) ∪
            Set.range (Complex.exp ∘ PiTower.piSchanuelExponents (k + 2)))) ≤
        Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            (insert Complex.I (Set.range (PiTower.piTowerFamily (k + 2))))) :=
      trdeg_le_of_injective
        (IntermediateField.inclusion
          (PiTower.schanuelField_le_adjoin_I_piTowerFamily (k + 2) (by omega)))
        (IntermediateField.inclusion_injective _)
    have hle : ((k + 3 : ℕ) : Cardinal) ≤
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (PiTower.piTowerFamily (k + 2)))) :=
      htr.trans (hmono.trans (PiTower.trdeg_adjoin_insert_I_le _))
    exact PiTower.algIndep_of_card_le_trdeg_adjoin (PiTower.piTowerFamily (k + 2)) hle

/-- **Concrete `(ℂ, exp)` Positive Side (`n = h + 1` suffices):**
For every `h ≥ 2`, `ComplexSchanuelProp (h + 1)` implies `Transcendental ℚ (tetration Real.pi h)`
and `∀ N : ℤ, tetration Real.pi h ≠ (N : ℝ)` (and implies the `(h + 1)`-tuple is `ℚ`-LI). -/
theorem complexSchanuelProp_implies_pi_tetration_transcendental {h : ℕ} (hh : 2 ≤ h)
    (hS : ComplexSchanuelProp (h + 1)) :
    LinearIndependent ℚ
      (eulerPiTowerTuple Complex.I (Real.pi : ℂ) ((Real.log Real.pi : ℝ) : ℂ)
        (fun j : Fin h => ((PiTower.tetration Real.pi (j.val + 1) : ℝ) : ℂ))) ∧
      Transcendental ℚ (PiTower.tetration Real.pi h) ∧
      (∀ N : ℤ, PiTower.tetration Real.pi h ≠ (N : ℝ)) := by
  have hSall : ∀ n ≤ h + 1, ComplexSchanuelProp n := fun n hn =>
    complexSchanuel_antitone hn hS
  have hind : AlgebraicIndependent ℚ (PiTower.piTowerFamily h) :=
    complexSchanuelLe_implies_algIndep_piTowerFamily hSall h (by omega) le_rfl
  have hind_pred : AlgebraicIndependent ℚ (PiTower.piTowerFamily (h - 1)) :=
    complexSchanuelLe_implies_algIndep_piTowerFamily hSall (h - 1) (by omega) (by omega)
  have htr_C : Transcendental ℚ (PiTower.piTowerFamily h ⟨h, Nat.lt_succ_self h⟩) :=
    hind.transcendental ⟨h, Nat.lt_succ_self h⟩
  have hval : PiTower.piTowerFamily h ⟨h, Nat.lt_succ_self h⟩ =
      ((PiTower.tetration Real.pi h : ℝ) : ℂ) := by
    cases h with
    | zero => omega
    | succ m => rfl
  rw [hval] at htr_C
  have htr_R : Transcendental ℚ (PiTower.tetration Real.pi h) :=
    PiTower.transcendental_real_of_ofReal htr_C
  let t : Fin h → ℂ := fun j => ((PiTower.tetration Real.pi (j.val + 1) : ℝ) : ℂ)
  let u : Fin (h + 1) → ℂ :=
    eulerPiTowerTuple Complex.I (Real.pi : ℂ) ((Real.log Real.pi : ℝ) : ℂ) t
  have hu_eq : u = PiTower.piSchanuelExponents h := by
    funext ⟨k, hk⟩
    dsimp only [u, eulerPiTowerTuple]
    split_ifs with hk0 hk1
    · subst hk0; rfl
    · subst hk1
      change ((Real.log Real.pi : ℝ) : ℂ) =
        ((PiTower.tetration Real.pi 0 : ℝ) : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)
      simp
    · rcases k with _ | _ | r
      · omega
      · omega
      · change ((PiTower.tetration Real.pi (r + 1) : ℝ) : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) =
          PiTower.piSchanuelExponents h ⟨r + 2, hk⟩
        rfl
  have hli : LinearIndependent ℚ u := by
    rw [hu_eq, Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℂ) * (Complex.I * (Real.pi : ℂ)) +
        (∑ j : Fin h, (g j.succ : ℂ) * ((PiTower.tetration Real.pi j.1 : ℝ) : ℂ)) *
          ((Real.log Real.pi : ℝ) : ℂ) = 0 := by
      rw [Fin.sum_univ_succ] at hg
      simp only [PiTower.piSchanuelExponents_zero, PiTower.piSchanuelExponents_succ,
        Rat.smul_def] at hg
      rw [Finset.sum_mul]
      simpa [mul_assoc] using hg
    have hreal_sum_im :
        ((∑ j : Fin h, (g j.succ : ℂ) * ((PiTower.tetration Real.pi j.1 : ℝ) : ℂ)) *
          ((Real.log Real.pi : ℝ) : ℂ)).im = 0 := by
      have hcast :
          (∑ j : Fin h, (g j.succ : ℂ) * ((PiTower.tetration Real.pi j.1 : ℝ) : ℂ)) *
            ((Real.log Real.pi : ℝ) : ℂ) =
            (((∑ j : Fin h, (g j.succ : ℝ) * PiTower.tetration Real.pi j.1) *
              Real.log Real.pi : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_im]
    have him0 : ((g 0 : ℂ) * (Complex.I * (Real.pi : ℂ))).im = (g 0 : ℝ) * Real.pi := by
      have hrat : (g 0 : ℂ) = (((g 0 : ℚ) : ℝ) : ℂ) := by norm_cast
      rw [hrat]
      simp [Complex.mul_im]
    have him := congrArg Complex.im hsum
    rw [Complex.add_im, hreal_sum_im, add_zero, Complex.zero_im, him0] at him
    have hg0 : g 0 = 0 := by
      exact_mod_cast (mul_eq_zero.mp him).resolve_right Real.pi_ne_zero
    rw [hg0, Rat.cast_zero, zero_mul, zero_add] at hsum
    have hlin_tet :
        ∑ j : Fin h, (g j.succ : ℂ) * ((PiTower.tetration Real.pi j.1 : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp hsum).resolve_right (Complex.ofReal_ne_zero.mpr PiTower.log_pi_ne_zero)
    obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, h = m + 1 := ⟨h - 1, by omega⟩
    subst hm_eq
    rw [Fin.sum_univ_succ] at hlin_tet
    simp only [Fin.val_zero, PiTower.tetration_zero, Complex.ofReal_one, mul_one,
      Fin.val_succ] at hlin_tet
    have hind_m : AlgebraicIndependent ℚ (PiTower.piTowerFamily m) := by
      simpa using hind_pred
    let P : MvPolynomial (Fin (m + 1)) ℚ :=
      MvPolynomial.C (g (Fin.succ 0)) +
        ∑ r : Fin m, MvPolynomial.C (g r.succ.succ) * MvPolynomial.X r.succ
    have hP_eval : MvPolynomial.aeval (PiTower.piTowerFamily m) P = 0 := by
      simp only [P, map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      have hterm : ∀ r : Fin m,
          (algebraMap ℚ ℂ (g r.succ.succ)) * PiTower.piTowerFamily m r.succ =
            (g r.succ.succ : ℂ) * ((PiTower.tetration Real.pi (r.1 + 1) : ℝ) : ℂ) :=
        fun _ => rfl
      simp_rw [hterm]
      simpa [eq_ratCast] using hlin_tet
    have hP_zero : P = 0 := (algebraicIndependent_iff.mp hind_m) P hP_eval
    intro i
    refine Fin.cases hg0 ?_ i
    intro j
    refine Fin.cases ?_ ?_ j
    · have hc0 := congrArg (fun p : MvPolynomial (Fin (m + 1)) ℚ => p.coeff 0) hP_zero
      simp only [P, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_C, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
      have hsum0 : ∑ r : Fin m,
          (MvPolynomial.C (g r.succ.succ) * MvPolynomial.X r.succ).coeff 0 = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      rw [hsum0, add_zero] at hc0
      exact hc0
    · intro r
      have hcr := congrArg
        (fun p : MvPolynomial (Fin (m + 1)) ℚ => p.coeff (Finsupp.single r.succ 1)) hP_zero
      simp only [P, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_C, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcr
      have hne0 : (0 : Fin (m + 1) →₀ ℕ) ≠ Finsupp.single r.succ 1 := by
        intro heq
        have := congrArg (fun f : Fin (m + 1) →₀ ℕ => f r.succ) heq
        simp at this
      rw [ite_eq_right hne0, zero_add] at hcr
      rw [Finset.sum_eq_single r] at hcr
      · simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] using hcr
      · intro s _ hsr
        have hne : Finsupp.single s.succ (1 : ℕ) ≠ Finsupp.single r.succ 1 := by
          intro heq
          have h1 := congrArg (fun f : Fin (m + 1) →₀ ℕ => f s.succ) heq
          simp [Fin.succ_inj, hsr] at h1
        simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]
      · intro hnot
        exact absurd (Finset.mem_univ r) hnot
  refine ⟨hli, htr_R, fun N hN => htr_R ?_⟩
  rw [hN]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))

/-- **Cyclic-kernel height-`(m + 2)` seed:**
Constructs the countable relatively algebraically closed partial exponential subfield `P₀` of
`ℂ` realizing `^h π_K = N` (`h = m + 2`, `N ≥ 2`) with exact cyclic kernel `ker P₀.E = 2 i gen₁ ℤ`. -/
private theorem exists_tower_seed_cyclic (m : ℕ) (N : ℤ) (hN : 2 ≤ N) :
    ∃ (gen : Fin (m + 2) → ℂ) (P₀ : PartialExpSubfield)
      (hy : ∀ j, towerY Complex.I gen j ∈ P₀.D),
      AlgebraicIndependent ↥(algCl (⊥ : IntermediateField ℚ ℂ)) gen ∧
      P₀.F = algCl (IntermediateField.adjoin ℚ (Set.range gen)) ∧
      LinearIndependent ℚ (towerY Complex.I gen) ∧
      P₀.D = Submodule.span ℚ (Set.range (towerY Complex.I gen)) ∧
      (∀ j, ((P₀.E ⟨_, hy j⟩ : ℂˣ) : ℂ) = towerEv (N : ℂ) gen j) ∧
      (∀ d : P₀.D, P₀.E d = 1 ↔ ∃ k : ℤ, (d : ℂ) = (k : ℂ) * (2 * Complex.I * gen 1)) := by
  classical
  obtain ⟨gen, hgen⟩ := exists_algebraicIndependent_algCl_bot (m + 2)
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  let Ω_sub : IntermediateField ℚ ℂ := algCl (IntermediateField.adjoin ℚ (Set.range gen))
  have hΩ_count : Countable ↥Ω_sub := by
    have : Countable ↥(IntermediateField.adjoin ℚ (Set.range gen)) :=
      countable_adjoin_rat (Set.countable_range gen)
    exact countable_algCl _
  have hΩ_algCl : ∀ z : ℂ, IsAlgebraic ↥Ω_sub z → z ∈ Ω_sub := algCl_relAlgClosed _
  have hgen_mem : ∀ r, gen r ∈ Ω_sub := fun r =>
    le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨r, rfl⟩)
  have hgen_ne : ∀ r, gen r ≠ 0 := fun r h0 =>
    hgen.transcendental r (by rw [h0]; exact isAlgebraic_zero)
  have hI_mem : Complex.I ∈ Ω_sub := by
    apply hΩ_algCl
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h0; have := congrArg (fun p : Polynomial ↥Ω_sub => p.eval 0) h0; simp at this
    · simp
  let y_C : Fin (m + 3) → ℂ := towerY Complex.I gen
  have hy_mem : ∀ j, y_C j ∈ Ω_sub := towerY_mem hI_mem hgen_mem
  have hy_ind : LinearIndependent ℚ y_C := linearIndependent_towerY hgen
  let D₀ : Submodule ℚ ℂ := Submodule.span ℚ (Set.range y_C)
  have hD₀_le : ∀ x ∈ D₀, x ∈ Ω_sub := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩; exact hy_mem j
    · exact Ω_sub.zero_mem
    · intro a b _ _ ha hb; exact Ω_sub.add_mem ha hb
    · intro q a _ ha
      rw [Rat.smul_def]
      exact Ω_sub.mul_mem (Ω_sub.algebraMap_mem q) ha
  let bD₀ : Module.Basis (Fin (m + 3)) ℚ D₀ := Module.Basis.span hy_ind
  have hbD₀ : ∀ j, (bD₀ j : ℂ) = y_C j := fun j =>
    congrArg Subtype.val (Module.Basis.span_apply hy_ind j)
  let U : Fin (m + 3) → ℚ → ℂˣ := fun j t =>
    if j.val = 0 then qRootUnit t else qPowUnit (towerEv (N : ℂ) gen j) t
  have hU_zero : ∀ j, U j 0 = 1 := by
    intro j; apply Units.ext
    simp only [U]; split_ifs <;> simp [qRootUnit, qPowUnit, qRoot_zero, qPow_zero]
  have hU_add : ∀ j t₁ t₂, U j (t₁ + t₂) = U j t₁ * U j t₂ := by
    intro j t₁ t₂; apply Units.ext
    simp only [U]; split_ifs <;> simp [qRootUnit, qPowUnit, qRoot_add, qPow_add]
  have hN_ne0 : N ≠ 0 := by omega
  have hU_one : ∀ j, ((U j 1 : ℂˣ) : ℂ) = towerEv (N : ℂ) gen j := by
    intro j
    simp only [U]
    split_ifs with h0
    · simp [qRootUnit, qRoot_one, towerEv, h0]
    · simp [qPowUnit, qPow_one (towerEv_ne_zero_C hN_ne0 hgen_ne j)]
  have hU_mem : ∀ j t, ((U j t : ℂˣ) : ℂ) ∈ Ω_sub := by
    intro j t
    simp only [U]
    split_ifs
    · exact qRoot_mem_of_relAlgClosed hΩ_algCl t
    · exact qPow_mem_of_relAlgClosed hΩ_algCl (towerEv_mem N hgen_mem j)
        (towerEv_ne_zero_C hN_ne0 hgen_ne j) t
  let E₀ : D₀ → ℂˣ := fun d => ∏ j, U j (bD₀.repr d j)
  have hE₀_zero : E₀ 0 = 1 := by simp [E₀, hU_zero]
  have hE₀_add : ∀ a b : D₀, E₀ (a + b) = E₀ a * E₀ b := by
    intro a b
    simp only [E₀, map_add, Finsupp.add_apply, hU_add]
    exact Finset.prod_mul_distrib
  have hE₀_mem : ∀ d : D₀, ((E₀ d : ℂˣ) : ℂ) ∈ Ω_sub := by
    intro d
    simp only [E₀, Units.coe_prod]
    exact prod_mem fun j _ => hU_mem j _
  have hE₀_single : ∀ (j : Fin (m + 3)) (t : ℚ), E₀ (t • bD₀ j) = U j t := by
    intro j t
    simp only [E₀, map_smul, bD₀.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij; simp [Ne.symm hij, hU_zero]
    · simp
  have hE₀_roots : ∀ ζ : ℂˣ, IsOfFinOrder ζ → ∃ d : D₀, E₀ d = ζ := by
    intro ζ hζ
    rcases exists_qRootUnit_of_isOfFinOrder hζ with ⟨q0, hq0⟩
    refine ⟨q0 • bD₀ 0, ?_⟩
    rw [hE₀_single, ← hq0]
    simp [U]
  have hN_neC : (N : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hN_B₀ : (N : ℂ) ∈ B₀ := by
    have : (N : ℂ) = algebraMap ℚ ℂ (N : ℚ) := by simp
    rw [this]; exact B₀.algebraMap_mem (N : ℚ)
  have hE₀_ker : ∀ d : D₀, E₀ d = 1 ↔ ∃ k : ℤ, (d : ℂ) = (k : ℂ) * (2 * Complex.I * gen 1) := by
    intro d
    let q : Fin (m + 3) → ℚ := bD₀.repr d
    have hd_sum : (d : ℂ) = ∑ j : Fin (m + 3), (q j : ℂ) * y_C j := by
      have h1 := congrArg (fun x : D₀ => (x : ℂ)) (bD₀.sum_repr d).symm
      rw [Submodule.coe_sum] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      change q j • (bD₀ j : ℂ) = (q j : ℂ) * y_C j
      rw [Rat.smul_def, hbD₀ j]
    constructor
    · intro h1
      have h1C : ((E₀ d : ℂˣ) : ℂ) = 1 := congrArg (fun u : ℂˣ => (u : ℂ)) h1
      let mm : ℕ := ∏ j : Fin (m + 3), (q j).den
      have hm_pos : 0 < mm := Finset.prod_pos fun j _ => (q j).pos
      have hex_int : ∀ j : Fin (m + 3), ∃ a : ℤ, (a : ℚ) = (mm : ℚ) * q j := by
        intro j
        rcases Finset.dvd_prod_of_mem (fun j' => (q j').den) (Finset.mem_univ j) with ⟨c, hc⟩
        refine ⟨(c : ℤ) * (q j).num, ?_⟩
        dsimp only [mm]
        rw [hc]
        have hqj := Rat.mul_den_eq_num (q j)
        push_cast
        linear_combination (c : ℚ) * hqj.symm
      choose a ha using hex_int
      have hroot_m : ((U 0 (q 0) : ℂˣ) : ℂ) ^ mm = (-1 : ℂ) ^ (a 0) := by
        change qRoot (q 0) ^ mm = (-1 : ℂ) ^ (a 0)
        dsimp only [qRoot]
        rw [← Complex.exp_nat_mul]
        have harg : (mm : ℂ) * ((q 0 : ℂ) * (Real.pi : ℂ) * Complex.I) =
            (a 0 : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
          have h0 : (a 0 : ℂ) = (mm : ℂ) * (q 0 : ℂ) := by exact_mod_cast ha 0
          linear_combination ((Real.pi : ℂ) * Complex.I) * h0.symm
        rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      have hpow_j : ∀ j : Fin (m + 3), j.val ≠ 0 →
          ((U j (q j) : ℂˣ) : ℂ) ^ mm = (towerEv (N : ℂ) gen j) ^ (a j) := by
        intro j hj0
        simp only [U, hj0, ite_false]
        change qPow (towerEv (N : ℂ) gen j) (q j) ^ mm = (towerEv (N : ℂ) gen j) ^ (a j)
        dsimp only [qPow]
        rw [← Complex.exp_nat_mul]
        have hw : towerEv (N : ℂ) gen j ≠ 0 := towerEv_ne_zero_C hN_ne0 hgen_ne j
        have harg : (mm : ℂ) * ((q j : ℂ) * Complex.log (towerEv (N : ℂ) gen j)) =
            (a j : ℂ) * Complex.log (towerEv (N : ℂ) gen j) := by
          have hj : (a j : ℂ) = (mm : ℂ) * (q j : ℂ) := by exact_mod_cast ha j
          linear_combination Complex.log (towerEv (N : ℂ) gen j) * hj.symm
        rw [harg, Complex.exp_int_mul, Complex.exp_log hw]
      have hpow_m : ∏ j : Fin (m + 3),
          (if j.val = 0 then (-1 : ℂ) ^ (a 0) else (towerEv (N : ℂ) gen j) ^ (a j)) = 1 := by
        have hpow := congrArg (fun z : ℂ => z ^ mm) h1C
        rw [one_pow] at hpow
        have hE_prod : ((E₀ d : ℂˣ) : ℂ) ^ mm = ∏ j : Fin (m + 3), ((U j (q j) : ℂˣ) : ℂ) ^ mm := by
          dsimp only [E₀, q]
          simp only [Units.coe_prod, Finset.prod_pow]
        rw [hE_prod] at hpow
        refine (Finset.prod_congr rfl fun j _ => ?_).symm.trans hpow
        by_cases hj0 : j.val = 0
        · have hj_eq : j = 0 := Fin.ext hj0
          subst hj_eq
          simp only [Fin.val_zero, ↓reduceIte, hroot_m]
        · simp [hj0, hpow_j j hj0]
      let e : Fin (m + 2) → ℤ := fun r =>
        if hr0 : r.val = 0 then 0 else a ⟨r.val, by omega⟩
      let c_B₀ : ℂ := (-1 : ℂ) ^ (a 0) * (N : ℂ) ^ (a (Fin.last (m + 2)))
      have hc_mem : c_B₀ ∈ B₀ :=
        B₀.mul_mem (zpow_mem (B₀.neg_mem B₀.one_mem) (a 0)) (zpow_mem hN_B₀ _)
      have hc_ne : c_B₀ ≠ 0 :=
        mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ hN_neC)
      have hprod_eq : c_B₀ * (∏ r : Fin (m + 2), gen r ^ (e r)) = 1 := by
        have hgen_prod :
            ∏ r : Fin (m + 2), gen r ^ (e r) =
              ∏ r : Fin (m + 1), gen r.succ ^ (a r.succ.castSucc) := by
          rw [Fin.prod_univ_succ]
          simp only [e, Fin.val_zero, ↓reduceDIte, zpow_zero, one_mul, Fin.val_succ]
          refine Finset.prod_congr rfl fun r _ => ?_
          simp [Fin.succ, Fin.castSucc]
        have hLHS_prod :
            ∏ j : Fin (m + 3),
              (if j.val = 0 then (-1 : ℂ) ^ (a 0) else (towerEv (N : ℂ) gen j) ^ (a j)) =
              c_B₀ * (∏ r : Fin (m + 1), gen r.succ ^ (a r.succ.castSucc)) := by
          rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
          have h0_term :
              (if (0 : Fin (m + 3)).val = 0 then (-1 : ℂ) ^ (a 0)
                else (towerEv (N : ℂ) gen 0) ^ (a 0)) = (-1 : ℂ) ^ (a 0) := by
            simp
          have hlast_term :
              (if (Fin.last (m + 1)).succ.val = 0 then (-1 : ℂ) ^ (a 0)
                else (towerEv (N : ℂ) gen (Fin.last (m + 1)).succ) ^
                  (a (Fin.last (m + 1)).succ)) =
                (N : ℂ) ^ (a (Fin.last (m + 2))) := by
            simp [towerEv, Fin.last]
          have hmid_term :
              ∏ r : Fin (m + 1),
                (if r.castSucc.succ.val = 0 then (-1 : ℂ) ^ (a 0)
                  else (towerEv (N : ℂ) gen r.castSucc.succ) ^ (a r.castSucc.succ)) =
                ∏ r : Fin (m + 1), gen r.succ ^ (a r.succ.castSucc) := by
            refine Finset.prod_congr rfl fun r _ => ?_
            have hr1 : r.castSucc.succ.val = r.val + 1 := rfl
            have hne0 : r.castSucc.succ.val ≠ 0 := by omega
            have hev_eq : towerEv (N : ℂ) gen r.castSucc.succ = gen r.succ := by
              have hr_lt' : r.castSucc.succ.val < m + 2 := by have := r.isLt; simp; omega
              unfold towerEv
              split_ifs
              · omega
              · have := r.isLt; simp at *; omega
              · rw [towerXn_of_lt gen hr_lt']
                exact congrArg gen (Fin.ext (by simp))
            have ha_eq : r.castSucc.succ = r.succ.castSucc := by
              ext; simp
            split_ifs with h0c
            · exact absurd h0c hne0
            · rw [hev_eq, ha_eq]
          rw [h0_term, hlast_term, hmid_term]
          dsimp only [c_B₀]
          ring
        rw [hgen_prod, ← hLHS_prod]
        exact hpow_m
      obtain ⟨he0, hc1⟩ := zpow_eq_zero_of_algIndep hgen hc_mem hc_ne hprod_eq
      have hsq : ((N : ℂ) ^ (a (Fin.last (m + 2)))) ^ 2 = 1 := by
        have h1 := congrArg (fun z : ℂ => z ^ 2) hc1
        have hneg1_sq : ((-1 : ℂ) ^ (a 0)) ^ 2 = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
          norm_num
        rw [one_pow] at h1
        change ((-1 : ℂ) ^ (a 0) * (N : ℂ) ^ (a (Fin.last (m + 2)))) ^ 2 = 1 at h1
        rwa [mul_pow, hneg1_sq, one_mul] at h1
      have ha_last : a (Fin.last (m + 2)) = 0 := by
        let p_last : ℕ := (a (Fin.last (m + 2))).toNat
        let n_last : ℕ := (-(a (Fin.last (m + 2)))).toNat
        have hsplit_last : a (Fin.last (m + 2)) = (p_last : ℤ) - (n_last : ℤ) := by
          dsimp only [p_last, n_last]; omega
        have hrew_last : (N : ℂ) ^ (a (Fin.last (m + 2))) =
            (N : ℂ) ^ p_last / (N : ℂ) ^ n_last := by
          rw [hsplit_last, zpow_sub₀ hN_neC, zpow_natCast, zpow_natCast]
        rw [hrew_last, div_pow, div_eq_one_iff_eq (pow_ne_zero 2 (pow_ne_zero _ hN_neC))] at hsq
        have hNC : (N : ℂ) = ((N.toNat : ℕ) : ℂ) := by
          exact_mod_cast (Int.toNat_of_nonneg (show (0 : ℤ) ≤ N by omega)).symm
        rw [hNC, ← pow_mul, ← pow_mul, mul_comm p_last 2, mul_comm n_last 2] at hsq
        have hnat_eq : N.toNat ^ (2 * p_last) = N.toNat ^ (2 * n_last) := by exact_mod_cast hsq
        have hstrict : StrictMono (fun k : ℕ => N.toNat ^ k) :=
          fun u v huv => Nat.pow_lt_pow_right (by omega) huv
        have h2 := hstrict.injective hnat_eq
        omega
      have ha_zero : ∀ j : Fin (m + 3), j ≠ 0 → a j = 0 := by
        intro j hj0
        have hjv0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        by_cases hjtop : j = Fin.last (m + 2)
        · exact hjtop ▸ ha_last
        · have hjlt : j.val < m + 2 := by
            have := j.isLt
            have hne : j.val ≠ m + 2 := fun h => hjtop (Fin.ext h)
            omega
          have her := he0 ⟨j.val, hjlt⟩
          simp only [e, hjv0, ↓reduceDIte] at her
          exact her
      have hq_zero : ∀ j : Fin (m + 3), j ≠ 0 → q j = 0 := by
        intro j hj0
        have hmq := ha j
        rw [ha_zero j hj0, Int.cast_zero] at hmq
        exact (mul_eq_zero.mp hmq.symm).resolve_left (Nat.cast_ne_zero.mpr hm_pos.ne')
      have hroot1 : qRoot (q 0) = 1 := by
        have hE_eq : ((E₀ d : ℂˣ) : ℂ) =
            qRoot (q 0) * ∏ j ∈ Finset.univ.erase (0 : Fin (m + 3)), ((U j (q j) : ℂˣ) : ℂ) := by
          simp only [E₀, Units.coe_prod]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 3)))]
          rfl
        have htail1 :
            ∏ j ∈ Finset.univ.erase (0 : Fin (m + 3)), ((U j (q j) : ℂˣ) : ℂ) = 1 := by
          refine Finset.prod_eq_one fun j hj => ?_
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          rw [hq_zero j hj0, hU_zero j, Units.val_one]
        rw [hE_eq, htail1, mul_one] at h1C
        exact h1C
      rcases (qRoot_eq_one_iff (q 0)).mp hroot1 with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hd_sum, Fin.sum_univ_succ]
      have htail0 : ∑ j : Fin (m + 2), (q j.succ : ℂ) * y_C j.succ = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hq_zero j.succ (Fin.succ_ne_zero j)]; simp
      rw [htail0, add_zero, hk]
      simp [y_C, towerY, towerXn]
      ring
    · rintro ⟨k, hk⟩
      have hd_eq : d = (2 * (k : ℚ)) • bD₀ 0 := by
        apply Subtype.ext
        rw [hk]
        change (k : ℂ) * (2 * Complex.I * gen 1) = (2 * (k : ℚ)) • (bD₀ 0 : ℂ)
        rw [Rat.smul_def, hbD₀ 0]
        simp [y_C, towerY, towerXn]
        ring
      rw [hd_eq, hE₀_single]
      apply Units.ext
      exact (qRoot_eq_one_iff (2 * (k : ℚ))).mpr ⟨k, rfl⟩
  let P₀ : PartialExpSubfield :=
    { F := Ω_sub
      hF_count := hΩ_count
      hF_algCl := hΩ_algCl
      D := D₀
      hD_le := hD₀_le
      E := E₀
      hE_zero := hE₀_zero
      hE_add := hE₀_add
      hE_mem := hE₀_mem
      hE_roots := hE₀_roots }
  have hy : ∀ j, towerY Complex.I gen j ∈ P₀.D := fun j => Submodule.subset_span ⟨j, rfl⟩
  refine ⟨gen, P₀, hy, hgen, rfl, hy_ind, rfl, ?_, hE₀_ker⟩
  intro j
  have hbj : (⟨towerY Complex.I gen j, hy j⟩ : D₀) = (1 : ℚ) • bD₀ j := by
    rw [one_smul]
    exact (Module.Basis.span_apply hy_ind j).symm
  change ((E₀ ⟨towerY Complex.I gen j, hy j⟩ : ℂˣ) : ℂ) = _
  rw [hbj, hE₀_single, hU_one]

/-- **Universal `^h π = N` Cyclic-Kernel Lock-1 Barrier (`∀ h ≥ 2`, `N ≥ 2`):**
For every height `h ≥ 2` and integer `N ≥ 2`, there exists a countable algebraically closed
characteristic-0 exponential field `(K, E)` with surjective `E` and exact cyclic kernel
`ker E = τ ℤ` (`τ = 2 * i_K * π_K`, `Transcendental ℚ τ`) realizing `^h π_K = N`
(`IsEulerPiTower E i_K π_K ℓ_K h _ t`, `t ⟨h - 1, _⟩ = N`) with `ℚ`-LI `(h + 1)`-tuple
`eulerPiTowerTuple i_K π_K ℓ_K t`, satisfying `ExpFieldSchanuelLe K E h`,
`SatisfiesSchanuelPredimUpTo K E h`, `SatisfiesSchanuelDefect K E 1`, `Strong4EFull`, `4E`,
`5E`, `6E`, `AIL`, `GS`, `Baker`, `HL`, and `LW`, while having `trdeg = h` (`defect = -1`) and
violating `ExpFieldSchanuelAt` and `ExpFieldSchanuelLe K E (h + 1)`. -/
theorem universal_pi_tower_cyclic_barrier (h : ℕ) (hh : 2 ≤ h) (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ i_K π_K ℓ_K : K) (t : Fin h → K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      τ = 2 * i_K * π_K ∧ Transcendental ℚ τ ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      Transcendental ℚ π_K ∧ IsEulerPiTower E i_K π_K ℓ_K h (by omega) t ∧
      t ⟨h - 1, by omega⟩ = (N : K) ∧
      LinearIndependent ℚ (eulerPiTowerTuple i_K π_K ℓ_K t) ∧
      ExpFieldSchanuelLe K E h ∧ SatisfiesSchanuelPredimUpTo K E h ∧
      Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            (Set.range (eulerPiTowerTuple i_K π_K ℓ_K t) ∪
              Set.range (fun k => ((E (eulerPiTowerTuple i_K π_K ℓ_K t k) : Kˣ) : K)))) =
        (h : Cardinal) ∧
      ¬ ExpFieldSchanuelAt K E (eulerPiTowerTuple i_K π_K ℓ_K t) ∧
      ¬ ExpFieldSchanuelLe K E (h + 1) ∧
      SatisfiesSchanuelDefect K E 1 ∧ SatisfiesSchanuelDefectSubspace K E 1 ∧
      ¬ SatisfiesSchanuelDefect K E 0 ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesStrongFourExp K E ∧
      SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
      SatisfiesAIL K E ∧ SatisfiesGelfondSchneider K E ∧
      SatisfiesBaker K E ∧ SatisfiesHermiteLindemann K E ∧
      SatisfiesLWOverQBar K E ∧ SatisfiesLW K E := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 2 := ⟨h - 2, by omega⟩
  obtain ⟨gen, P₀, hy, hgen, hF, hy_ind, hD, hE, hkerC⟩ :=
    exists_tower_seed_cyclic m N hN
  let K_sub : IntermediateField ℚ ℂ := elaField P₀
  let K := ↥K_sub
  have : IsAlgClosed K := isAlgClosed_elaField P₀
  have : Countable K := countable_elaField P₀
  let E : K → Kˣ := elaExp P₀
  have h0 : E 0 = 1 := elaExp_zero P₀
  have hadd : ∀ a b : K, E (a + b) = E a * E b := elaExp_add P₀
  have hsurj : Function.Surjective E := elaExp_surjective P₀
  have hF_le : P₀.F ≤ K_sub := elaChain_F_le_elaField P₀ 0
  have hgenF : ∀ r, gen r ∈ P₀.F := by
    rw [hF]
    exact fun r => le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨r, rfl⟩)
  have hIF : Complex.I ∈ P₀.F := by
    apply P₀.hF_algCl
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h0'; have := congrArg (fun p : Polynomial ↥P₀.F => p.eval 0) h0'; simp at this
    · simp
  let i_K : K := ⟨Complex.I, hF_le hIF⟩
  let g : Fin (m + 2) → K := fun r => ⟨gen r, hF_le (hgenF r)⟩
  let ℓ_K : K := g 0
  let π_K : K := g 1
  let τ : K := 2 * i_K * π_K
  let t : Fin (m + 2) → K := fun j => towerEv (N : K) g ⟨j.val + 1, by omega⟩
  let f : K →ₗ[ℚ] ℂ := Submodule.subtype K_sub.toSubalgebra.toSubmodule
  have hf_inj : Function.Injective f := Subtype.val_injective
  have hval : ∀ j, ((towerY i_K g j : K) : ℂ) = towerY Complex.I gen j := fun j =>
    towerY_map K_sub.val i_K g j
  have hfy : f ∘ towerY i_K g = towerY Complex.I gen := funext hval
  let D₀ : Submodule ℚ K := P₀.D.comap (Submodule.subtype (elaField P₀).toSubmodule)
  have hDspan : P₀.D = (Submodule.span ℚ (Set.range (towerY i_K g))).map f := by
    rw [hD, Submodule.map_span, ← Set.range_comp, hfy]
  have hD_eq : D₀ = Submodule.span ℚ (Set.range (towerY i_K g)) := by
    change P₀.D.comap f = _
    rw [hDspan]
    exact Submodule.comap_map_eq_of_injective hf_inj _
  have hy_indK : LinearIndependent ℚ (towerY i_K g) :=
    LinearIndependent.of_comp f (hfy ▸ hy_ind)
  have hg_ind : AlgebraicIndependent ℚ g := by
    have hQ : AlgebraicIndependent ℚ gen :=
      hgen.restrictScalars (algebraMap ℚ ↥(algCl (⊥ : IntermediateField ℚ ℂ))).injective
    exact AlgebraicIndependent.of_comp K_sub.val hQ
  have hEv : ∀ j, ((E (towerY i_K g j) : Kˣ) : K) = towerEv (N : K) g j := by
    intro j
    apply Subtype.ext
    have hx : ((towerY i_K g j : K) : ℂ) ∈ (elaChain P₀ 0).D := by
      rw [hval]; exact hy j
    change ((elaExpC P₀ (towerY i_K g j) : ℂˣ) : ℂ) = _
    rw [elaExpC_eq_stage P₀ _ 0 hx]
    have h1 : ((elaChain P₀ 0).E ⟨_, hx⟩ : ℂˣ) = P₀.E ⟨_, hy j⟩ := by
      congr 1; exact Subtype.ext (hval j)
    rw [h1, hE j]
    have h2 := towerEv_map K_sub.val (N : K) g j
    simp only [map_intCast] at h2
    exact h2.symm
  have hi_sq : i_K ^ 2 = -1 := by
    apply Subtype.ext; change Complex.I ^ 2 = -1; exact Complex.I_sq
  have hπ : Transcendental ℚ π_K := hg_ind.transcendental 1
  have hi0 : i_K ≠ 0 := by
    intro h0eq
    rw [h0eq] at hi_sq
    norm_num at hi_sq
  have hialg : IsAlgebraic ℚ i_K :=
    IsAlgebraic.of_pow (n := 2) two_pos (by rw [hi_sq]; exact isAlgebraic_one.neg)
  have hτ : Transcendental ℚ τ := by
    have h2i : IsAlgebraic ℚ (2 * i_K) := (isAlgebraic_natCast 2).mul hialg
    have h2i0 : 2 * i_K ≠ 0 := mul_ne_zero two_ne_zero hi0
    simpa [τ, mul_assoc] using transcendental_mul_of_isAlgebraic h2i h2i0 hπ
  have hker : ∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ := by
    intro z
    rw [elaExp_ker P₀ z]
    constructor
    · rintro ⟨hzD, hEz⟩
      rcases (hkerC ⟨z.1, hzD⟩).mp hEz with ⟨k, hk⟩
      refine ⟨k, Subtype.ext ?_⟩
      change (z : ℂ) = K_sub.val ((k : K) * τ)
      simp only [τ, map_mul, map_intCast, map_ofNat]
      exact hk
    · rintro ⟨k, hk⟩
      have hkC : (z : ℂ) = (k : ℂ) * (2 * Complex.I * gen 1) := by
        have h1 : (z : ℂ) = K_sub.val ((k : K) * τ) := congrArg (fun w : K => (w : ℂ)) hk
        simp only [τ, map_mul, map_intCast, map_ofNat] at h1
        exact h1
      have hzD : z.1 ∈ P₀.D := by
        have hmem : (2 * (k : ℚ)) • towerY Complex.I gen 0 ∈ P₀.D :=
          P₀.D.smul_mem _ (hy 0)
        have h1m : 1 < m + 2 := by omega
        have hEq : (2 * (k : ℚ)) • towerY Complex.I gen 0 = (z : ℂ) := by
          rw [hkC, Rat.smul_def, towerY, towerXn]
          simp only [Fin.val_zero, ↓reduceIte, h1m, ↓reduceDIte]
          have h1fin : (⟨1, h1m⟩ : Fin (m + 2)) = 1 :=
            Fin.ext (by simp [Nat.mod_eq_of_lt (a := 1) (b := m + 2) h1m])
          rw [h1fin]
          push_cast; ring
        exact hEq ▸ hmem
      exact ⟨hzD, (hkerC ⟨z.1, hzD⟩).mpr ⟨k, hkC⟩⟩
  have ht0 : t ⟨0, by omega⟩ = π_K := by
    simp [t, towerEv, towerXn, π_K]
  have htj : ∀ (j : ℕ) (hj : j + 1 < m + 2),
      t ⟨j, by omega⟩ = g ⟨j + 1, hj⟩ := by
    intro j hj
    simp [t, towerEv, towerXn, show j ≠ m + 1 by omega, show j ≤ m by omega]
  have htop : t ⟨m + 2 - 1, by omega⟩ = (N : K) := by
    simp [t, towerEv]
  have hu_eq : eulerPiTowerTuple i_K π_K ℓ_K t = towerY i_K g := by
    funext ⟨k, hk⟩
    dsimp only [eulerPiTowerTuple]
    split_ifs with hk0 hk1
    · subst hk0; simp [towerY, towerXn, π_K]
    · subst hk1; simp [towerY, towerXn, ℓ_K]
    · rcases k with _ | _ | r
      · omega
      · omega
      · have hr_lt : r + 1 < m + 2 := by omega
        have heq_idx : (⟨r + 1 + 1 - 2, by omega⟩ : Fin (m + 2)) = ⟨r, by omega⟩ :=
          Fin.ext (by simp)
        rw [heq_idx, htj r hr_lt]
        simp [towerY, towerXn, ℓ_K, hr_lt]
  have hEiπ : ((E (i_K * π_K) : Kˣ) : K) = -1 := by
    have h0' := hEv 0
    have hy0 : towerY i_K g 0 = i_K * π_K := by simp [towerY, towerXn, π_K]
    rw [hy0] at h0'
    simpa [towerEv] using h0'
  have hEℓ : ((E ℓ_K : Kˣ) : K) = π_K := by
    have h1' := hEv 1
    have hy1 : towerY i_K g 1 = ℓ_K := by simp [towerY, towerXn, ℓ_K]
    rw [hy1] at h1'
    simpa [towerEv, towerXn, π_K] using h1'
  have ht_step : ∀ (j : ℕ) (hj : j + 1 < m + 2),
      ((E (t ⟨j, by omega⟩ * ℓ_K) : Kˣ) : K) = t ⟨j + 1, hj⟩ := by
    intro j hj
    have hstep := hEv ⟨j + 2, by omega⟩
    have hyj : towerY i_K g ⟨j + 2, by omega⟩ = t ⟨j, by omega⟩ * ℓ_K := by
      rw [htj j hj]
      simp [towerY, towerXn, ℓ_K, hj]
    rw [hyj] at hstep
    exact hstep
  let htow : IsEulerPiTower E i_K π_K ℓ_K (m + 2) (by omega) t :=
    { hi_sq := hi_sq
      hEiπ := hEiπ
      hEℓ := hEℓ
      ht_zero := ht0
      ht_step := ht_step }
  have hu_li : LinearIndependent ℚ (eulerPiTowerTuple i_K π_K ℓ_K t) := by
    rwa [hu_eq]
  have hpred : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
      ExponentialFieldBarrier.ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top :=
    fun V hV hnot =>
      ela_predim_avoiding P₀
        (tower_predim_proper m N (by omega) gen P₀ hy hgen hy_ind hD hE) V hV hnot
  have hrank : Module.finrank ℚ D₀ = m + 3 := by
    rw [hD_eq, finrank_span_eq_card hy_indK, Fintype.card_fin]
  have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
  have hUp : SatisfiesSchanuelPredimUpTo K E (m + 2) :=
    satisfiesSchanuelPredimUpTo_of_predim_avoiding_subspace E D₀ (by omega) hpred
  have hSle : ExpFieldSchanuelLe K E (m + 2) :=
    expFieldSchanuelLe_of_predimUpTo h0 hadd hUp
  have hD₀_ne : D₀ ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨towerY i_K g 0, hD_eq ▸ Submodule.subset_span ⟨0, rfl⟩, hy_indK.ne_zero 0⟩
  have hS1 : SatisfiesSchanuelDefectSubspace K E 1 :=
    satisfiesSchanuelDefectSubspace_one_of_predim_avoiding E D₀ hD₀_ne hpred
  have hT1 : SatisfiesSchanuelDefect K E 1 :=
    satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd hS1
  have htop_alg : IsAlgebraic ℚ (t ⟨m + 2 - 1, by omega⟩) := by
    rw [htop]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (N : ℚ))
  have htr_le : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range (eulerPiTowerTuple i_K π_K ℓ_K t) ∪
          Set.range (fun k => ((E (eulerPiTowerTuple i_K π_K ℓ_K t k) : Kˣ) : K)))) ≤
      ((m + 2 : ℕ) : Cardinal) :=
    eulerPiTower_trdeg_le_of_top_isAlgebraic (by omega) htow htop_alg
  obtain ⟨htr_eq, hnotAt, hnotLe⟩ :=
    exact_trdeg_of_defect_one_and_le hT1 hu_li htr_le
  have hT0 : ¬ SatisfiesSchanuelDefect K E 0 := by
    intro h0def
    apply hnotAt
    intro hli
    have h1 := h0def (m + 3) (eulerPiTowerTuple i_K π_K ℓ_K t) hli
    rwa [trdeg_adjoin_algCl_eq, Nat.cast_zero, add_zero] at h1
  have hanchor : ∃ d₁ ∈ D₀, Transcendental ℚ d₁ :=
    ⟨towerY i_K g 0, hD_eq ▸ Submodule.subset_span ⟨0, rfl⟩, by
      have hy0 : towerY i_K g 0 = i_K * π_K := by simp [towerY, towerXn, π_K]
      rw [hy0]
      exact transcendental_mul_of_isAlgebraic hialg hi0 hπ⟩
  have hLWQ : SatisfiesLWOverQBar K E :=
    satisfiesLWOverQBar_of_predim_avoiding_subspace E h0 hadd D₀ hanchor hpred
  have hAIL : SatisfiesAIL K E := by
    refine satisfiesAIL_of_predim_avoiding_subspace E h0 hadd D₀
      ⟨towerY i_K g 1, hD_eq ▸ Submodule.subset_span ⟨1, rfl⟩, ?_⟩ hpred
    have hy1 : towerY i_K g 1 = ℓ_K := by simp [towerY, towerXn, ℓ_K]
    rw [hy1, hEℓ]
    exact hπ
  obtain ⟨-, hHL, hGS, hBaker, h4, h5, h6⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  have hS4F : SatisfiesStrongFourExpFull K E := strongFourExpFull_of_ail h0 hadd hAIL
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    E, τ, i_K, π_K, ℓ_K, t,
    h0, hadd, hsurj, rfl, hτ, hker, hπ, htow, htop, hu_li, hSle, hUp,
    htr_eq, hnotAt, hnotLe, hT1, hS1, hT0,
    hS4F, satisfiesStrongFourExp_of_full hS4F, h4, h5, h6,
    hAIL, hGS, hBaker, hHL, hLWQ, satisfiesLW_of_satisfiesLWOverQBar hLWQ⟩

/-- **Universal `^h π = N` Lock-1 Minimality Theorem (`∀ h ≥ 2`, exact rank `n = h + 1`):**
Packages both directions uniformly for every height `h ≥ 2`:
1. **Positive side (`n = h + 1` suffices):** Abstract `ExpFieldSchanuelAt` on the `(h + 1)`-tuple
   `eulerPiTowerTuple i_K π_K ℓ_K t` refutes `t_h ∈ ℚ` and `t_h = N`, and on `(ℂ, exp)`
   `ComplexSchanuelProp (h + 1)` implies `Transcendental ℚ (tetration Real.pi h)`.
2. **Barrier side (`n = h` strictly insufficient):** For every `N ≥ 2`, an algebraically closed
   char-0 exponential field `(K, E)` with cyclic kernel `τ ℤ` realizes `^h π_K = N` together with
   `ExpFieldSchanuelLe K E h`, `Strong4EFull`, `4E`, `5E`, `6E`, `AIL`, `GS`, `Baker`, `HL`, `LW`,
   and defect-1 Schanuel, while `trdeg = h < h + 1` so `ExpFieldSchanuelLe K E (h + 1)` fails. -/
theorem universal_pi_tower_lock1_minimality (h : ℕ) (hh : 2 ≤ h) :
    (∀ (K : Type) [Field K] [CharZero K] (E : K → Kˣ) (i_K π_K ℓ_K : K) (t : Fin h → K),
      IsEulerPiTower E i_K π_K ℓ_K h (by omega) t →
      LinearIndependent ℚ (eulerPiTowerTuple i_K π_K ℓ_K t) →
      ExpFieldSchanuelAt K E (eulerPiTowerTuple i_K π_K ℓ_K t) →
      Transcendental ℚ (t ⟨h - 1, by omega⟩) ∧
        (¬ ∃ q : ℚ, t ⟨h - 1, by omega⟩ = (q : K)) ∧
        (∀ N : ℤ, t ⟨h - 1, by omega⟩ ≠ (N : K))) ∧
    (ComplexSchanuelProp (h + 1) →
      Transcendental ℚ (PiTower.tetration Real.pi h) ∧
        (∀ N : ℤ, PiTower.tetration Real.pi h ≠ (N : ℝ))) ∧
    (∀ (N : ℤ), 2 ≤ N →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
        (E : K → Kˣ) (τ i_K π_K ℓ_K : K) (t : Fin h → K),
        E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
        τ = 2 * i_K * π_K ∧ Transcendental ℚ τ ∧
        (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
        Transcendental ℚ π_K ∧ IsEulerPiTower E i_K π_K ℓ_K h (by omega) t ∧
        t ⟨h - 1, by omega⟩ = (N : K) ∧
        LinearIndependent ℚ (eulerPiTowerTuple i_K π_K ℓ_K t) ∧
        ExpFieldSchanuelLe K E h ∧ SatisfiesSchanuelDefect K E 1 ∧
        SatisfiesStrongFourExpFull K E ∧ SatisfiesAIL K E ∧ SatisfiesLW K E ∧
        Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range (eulerPiTowerTuple i_K π_K ℓ_K t) ∪
                Set.range (fun k => ((E (eulerPiTowerTuple i_K π_K ℓ_K t k) : Kˣ) : K)))) =
          (h : Cardinal) ∧
        ¬ ExpFieldSchanuelLe K E (h + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ E i_K π_K ℓ_K t htow hli hS
    exact ⟨schanuelAt_eulerPiTower_implies_transcendental hh htow hli hS,
      schanuelAt_eulerPiTower_not_rat_and_ne_int hh htow hli hS⟩
  · intro hS
    obtain ⟨_, htr, hne⟩ := complexSchanuelProp_implies_pi_tetration_transcendental hh hS
    exact ⟨htr, hne⟩
  · intro N hN
    obtain ⟨K, i1, i2, i3, i4, E, τ, i_K, π_K, ℓ_K, t,
      h0, hadd, hsurj, hτeq, hτ, hker, hπ, htow, htop, hli, hSle, _,
      htreq, _, hnotLe, hT1, _, _, hS4F, _, _, _, _, hAIL, _, _, _, _, hLW⟩ :=
      universal_pi_tower_cyclic_barrier h hh N hN
    exact ⟨K, i1, i2, i3, i4, E, τ, i_K, π_K, ℓ_K, t,
      h0, hadd, hsurj, hτeq, hτ, hker, hπ, htow, htop, hli, hSle, hT1, hS4F, hAIL, hLW,
      htreq, hnotLe⟩

/-- Specialization of `universal_pi_tower_lock1_minimality` to `h = 2` (`π^π = N`, exact rank `3`). -/
theorem pi_tower_lock1_minimality_h2 :
    (ComplexSchanuelProp 3 →
      Transcendental ℚ (PiTower.tetration Real.pi 2) ∧
        (∀ N : ℤ, PiTower.tetration Real.pi 2 ≠ (N : ℝ))) ∧
    (∀ (N : ℤ), 2 ≤ N →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
        (E : K → Kˣ) (τ i_K π_K ℓ_K : K) (t : Fin 2 → K),
        E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
        (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
        IsEulerPiTower E i_K π_K ℓ_K 2 (by decide) t ∧
        t ⟨1, by decide⟩ = (N : K) ∧
        ExpFieldSchanuelLe K E 2 ∧ SatisfiesStrongFourExpFull K E ∧
        ¬ ExpFieldSchanuelLe K E 3) := by
  obtain ⟨_, hpos, hbar⟩ := universal_pi_tower_lock1_minimality 2 le_rfl
  refine ⟨hpos, fun N hN => ?_⟩
  obtain ⟨K, i1, i2, i3, i4, E, τ, i_K, π_K, ℓ_K, t,
    h0, hadd, hsurj, _, _, hker, _, htow, htop, _, hSle, _, hS4F, _, _, _, hnotLe⟩ := hbar N hN
  exact ⟨K, i1, i2, i3, i4, E, τ, i_K, π_K, ℓ_K, t,
    h0, hadd, hsurj, hker, htow, htop, hSle, hS4F, hnotLe⟩

/-- Specialization of `universal_pi_tower_lock1_minimality` to `h = 3` (`^3 π = N`, exact rank `4`). -/
theorem pi_tower_lock1_minimality_h3 :
    (ComplexSchanuelProp 4 →
      Transcendental ℚ (PiTower.tetration Real.pi 3) ∧
        (∀ N : ℤ, PiTower.tetration Real.pi 3 ≠ (N : ℝ))) ∧
    (∀ (N : ℤ), 2 ≤ N →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
        (E : K → Kˣ) (τ i_K π_K ℓ_K : K) (t : Fin 3 → K),
        E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
        (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
        IsEulerPiTower E i_K π_K ℓ_K 3 (by decide) t ∧
        t ⟨2, by decide⟩ = (N : K) ∧
        ExpFieldSchanuelLe K E 3 ∧ SatisfiesStrongFourExpFull K E ∧
        ¬ ExpFieldSchanuelLe K E 4) := by
  obtain ⟨_, hpos, hbar⟩ := universal_pi_tower_lock1_minimality 3 (by decide)
  refine ⟨hpos, fun N hN => ?_⟩
  obtain ⟨K, i1, i2, i3, i4, E, τ, i_K, π_K, ℓ_K, t,
    h0, hadd, hsurj, _, _, hker, _, htow, htop, _, hSle, _, hS4F, _, _, _, hnotLe⟩ := hbar N hN
  exact ⟨K, i1, i2, i3, i4, E, τ, i_K, π_K, ℓ_K, t,
    h0, hadd, hsurj, hker, htow, htop, hSle, hS4F, hnotLe⟩

/-- Specialization of `universal_pi_tower_lock1_minimality` to `h = 4` (`^4 π = N`, exact rank `5`). -/
theorem pi_tower_lock1_minimality_h4 :
    (ComplexSchanuelProp 5 →
      Transcendental ℚ (PiTower.tetration Real.pi 4) ∧
        (∀ N : ℤ, PiTower.tetration Real.pi 4 ≠ (N : ℝ))) ∧
    (∀ (N : ℤ), 2 ≤ N →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
        (E : K → Kˣ) (τ i_K π_K ℓ_K : K) (t : Fin 4 → K),
        E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
        (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
        IsEulerPiTower E i_K π_K ℓ_K 4 (by decide) t ∧
        t ⟨3, by decide⟩ = (N : K) ∧
        ExpFieldSchanuelLe K E 4 ∧ SatisfiesStrongFourExpFull K E ∧
        ¬ ExpFieldSchanuelLe K E 5) := by
  obtain ⟨_, hpos, hbar⟩ := universal_pi_tower_lock1_minimality 4 (by decide)
  refine ⟨hpos, fun N hN => ?_⟩
  obtain ⟨K, i1, i2, i3, i4, E, τ, i_K, π_K, ℓ_K, t,
    h0, hadd, hsurj, _, _, hker, _, htow, htop, _, hSle, _, hS4F, _, _, _, hnotLe⟩ := hbar N hN
  exact ⟨K, i1, i2, i3, i4, E, τ, i_K, π_K, ℓ_K, t,
    h0, hadd, hsurj, hker, htow, htop, hSle, hS4F, hnotLe⟩

/-- Specialization of `universal_pi_tower_lock1_minimality` to `h = 5` (`^5 π = N`, exact rank `6`). -/
theorem pi_tower_lock1_minimality_h5 :
    (ComplexSchanuelProp 6 →
      Transcendental ℚ (PiTower.tetration Real.pi 5) ∧
        (∀ N : ℤ, PiTower.tetration Real.pi 5 ≠ (N : ℝ))) ∧
    (∀ (N : ℤ), 2 ≤ N →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
        (E : K → Kˣ) (τ i_K π_K ℓ_K : K) (t : Fin 5 → K),
        E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
        (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
        IsEulerPiTower E i_K π_K ℓ_K 5 (by decide) t ∧
        t ⟨4, by decide⟩ = (N : K) ∧
        ExpFieldSchanuelLe K E 5 ∧ SatisfiesStrongFourExpFull K E ∧
        ¬ ExpFieldSchanuelLe K E 6) := by
  obtain ⟨_, hpos, hbar⟩ := universal_pi_tower_lock1_minimality 5 (by decide)
  refine ⟨hpos, fun N hN => ?_⟩
  obtain ⟨K, i1, i2, i3, i4, E, τ, i_K, π_K, ℓ_K, t,
    h0, hadd, hsurj, _, _, hker, _, htow, htop, _, hSle, _, hS4F, _, _, _, hnotLe⟩ := hbar N hN
  exact ⟨K, i1, i2, i3, i4, E, τ, i_K, π_K, ℓ_K, t,
    h0, hadd, hsurj, hker, htow, htop, hSle, hS4F, hnotLe⟩

/-! ## Section 3: Universal `^h r = N` (`r ∈ ℚ_{>1}`, `r ∉ ℤ`) Lock-1 Minimality (`∀ h ≥ 4`, Exact Rank `n = h - 1`) -/

/-- The `(h - 1)`-tuple `(ℓ_K, t_2 * ℓ_K, t_3 * ℓ_K, ..., t_{h-1} * ℓ_K)` associated with an
`h`-height rational-base tower `t : Fin h → K` (`t ⟨0, _⟩ = t_1 = r`, `t ⟨1, _⟩ = t_2`, ...,
`t ⟨h - 1, _⟩ = t_h`). -/
def ratTowerTuple {K : Type*} [Mul K] (ℓ_K : K) {h : ℕ} (t : Fin h → K)
    (k : Fin (h - 1)) : K :=
  if _hk0 : k.val = 0 then ℓ_K else t ⟨k.val, by omega⟩ * ℓ_K

/-- Abstract `h`-height rational-base tetration relation (`h ≥ 4`) in an exponential field
`(K, E)`: `E ℓ_K = r`, `t_1 = r`, `E (r * ℓ_K) = t_2` (`t_2` algebraic irrational over `ℚ`),
and `E (t_j * ℓ_K) = t_{j+1}` for `2 ≤ j < h`. -/
structure IsRationalTower {K : Type} [Field K] [CharZero K] (E : K → Kˣ) (r : ℚ) (ℓ_K : K)
    (h : ℕ) (hh : 4 ≤ h) (t : Fin h → K) : Prop where
  hEℓ : ((E ℓ_K : Kˣ) : K) = (r : K)
  ht_zero : t ⟨0, by omega⟩ = (r : K)
  ht_one_E : ((E ((r : K) * ℓ_K) : Kˣ) : K) = t ⟨1, by omega⟩
  ht_one_alg : IsAlgebraic ℚ (t ⟨1, by omega⟩)
  ht_one_irr : ¬ ∃ q : ℚ, (q : K) = t ⟨1, by omega⟩
  ht_step : ∀ (j : ℕ), 1 ≤ j → ∀ (hj : j + 1 < h),
    ((E (t ⟨j, by omega⟩ * ℓ_K) : Kˣ) : K) = t ⟨j + 1, hj⟩

/-- **Upper transcendence-degree bound for `^h r` (`h ≥ 4`) under `t_h ∈ ℚ̄`:**
If `t ⟨h - 1, _⟩` is algebraic over `ℚ`, then all `2(h - 1)` coordinates of
`ratTowerTuple ℓ_K t` and its exponentials are algebraic over the `h - 2` elements
`(ℓ_K, t_3, ..., t_{h-1})`, giving `trdeg_ℚ ≤ h - 2`. -/
theorem rationalTower_trdeg_le_of_top_isAlgebraic {K : Type} [Field K] [CharZero K]
    {E : K → Kˣ} {r : ℚ} {ℓ_K : K} {h : ℕ} (hh : 4 ≤ h) {t : Fin h → K}
    (htow : IsRationalTower E r ℓ_K h hh t)
    (halg : IsAlgebraic ℚ (t ⟨h - 1, by omega⟩)) :
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range (ratTowerTuple ℓ_K t) ∪
            Set.range (fun k => ((E (ratTowerTuple ℓ_K t k) : Kˣ) : K)))) ≤
      ((h - 2 : ℕ) : Cardinal) := by
  let u : Fin (h - 1) → K := ratTowerTuple ℓ_K t
  let g : Fin (h - 2) → K := fun j =>
    if hj0 : j.val = 0 then ℓ_K else t ⟨j.val + 1, by omega⟩
  let G : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g)
  have hg_mem : ∀ j : Fin (h - 2), g j ∈ G := fun j =>
    IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hℓ_G : ℓ_K ∈ G := by
    have h0 : g ⟨0, by omega⟩ = ℓ_K := by simp [g]
    rw [← h0]
    exact hg_mem ⟨0, by omega⟩
  have ht_G : ∀ (j : ℕ), 2 ≤ j → ∀ (hj : j + 1 < h), t ⟨j, by omega⟩ ∈ G := by
    intro j hj2 hj
    have hval : g ⟨j - 1, by omega⟩ = t ⟨j, by omega⟩ := by
      have hne : j - 1 ≠ 0 := by omega
      simp [g, hne, show j - 1 + 1 = j by omega]
    rw [← hval]
    exact hg_mem ⟨j - 1, by omega⟩
  have hmemAlg : ∀ z ∈ G, IsAlgebraic ↥G z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨z, hz⟩
  have ht1_algG : IsAlgebraic ↥G (t ⟨1, by omega⟩) := htow.ht_one_alg.tower_top ↥G
  have halg_all : ∀ x ∈ Set.range u ∪ Set.range (fun k => ((E (u k) : Kˣ) : K)),
      IsAlgebraic ↥G x := by
    rintro x (⟨⟨k, hk⟩, rfl⟩ | ⟨⟨k, hk⟩, rfl⟩)
    · dsimp only [u, ratTowerTuple]
      split_ifs with hk0
      · exact hmemAlg _ hℓ_G
      · by_cases hk1 : k = 1
        · subst hk1
          exact ht1_algG.mul (hmemAlg _ hℓ_G)
        · have hk2 : 2 ≤ k := by omega
          have hk_lt : k + 1 < h := by omega
          exact hmemAlg _ (G.mul_mem (ht_G k hk2 hk_lt) hℓ_G)
    · change IsAlgebraic ↥G ((E (u ⟨k, hk⟩) : Kˣ) : K)
      dsimp only [u, ratTowerTuple]
      split_ifs with hk0
      · rw [htow.hEℓ]
        exact hmemAlg _ (SubfieldClass.ratCast_mem G r)
      · have hk1 : 1 ≤ k := by omega
        have hk_lt : k + 1 < h := by omega
        rw [htow.ht_step k hk1 hk_lt]
        by_cases htop : k + 1 = h - 1
        · have hidx : (⟨k + 1, hk_lt⟩ : Fin h) = ⟨h - 1, by omega⟩ := Fin.ext htop
          rw [hidx]
          exact halg.tower_top ↥G
        · have hk2 : 2 ≤ k + 1 := by omega
          have hk1_lt : (k + 1) + 1 < h := by omega
          exact hmemAlg _ (ht_G (k + 1) hk2 hk1_lt)
  exact (trdeg_adjoin_le_of_forall_isAlgebraic G halg_all).trans
    ((trdeg_adjoin_le_card (K := ℚ) (E := K) (Set.range g)).trans
      (by simpa using Cardinal.mk_range_le (f := g)))

/-- **Universal Positive Side (`n = h - 1` suffices for `^h r`):**
If `ExpFieldSchanuelAt K E` holds on the `ℚ`-LI `(h - 1)`-tuple `ratTowerTuple ℓ_K t`, then
`t_h` is transcendental over `ℚ`. -/
theorem schanuelAt_rationalTower_implies_transcendental {K : Type} [Field K] [CharZero K]
    {E : K → Kˣ} {r : ℚ} {ℓ_K : K} {h : ℕ} (hh : 4 ≤ h) {t : Fin h → K}
    (htow : IsRationalTower E r ℓ_K h hh t)
    (hli : LinearIndependent ℚ (ratTowerTuple ℓ_K t))
    (hS : ExpFieldSchanuelAt K E (ratTowerTuple ℓ_K t)) :
    Transcendental ℚ (t ⟨h - 1, by omega⟩) := by
  intro halg
  have hge := hS hli
  have hle := rationalTower_trdeg_le_of_top_isAlgebraic hh htow halg
  have hbad : h - 1 ≤ h - 2 := by exact_mod_cast (hge.trans hle)
  omega

/-- Corollary: `ExpFieldSchanuelAt K E (ratTowerTuple ℓ_K t)` with `LinearIndependent ℚ` rules
out `t_h ∈ ℚ` and `t_h = N` for all `N : ℤ`. -/
theorem schanuelAt_rationalTower_not_rat_and_ne_int {K : Type} [Field K] [CharZero K]
    {E : K → Kˣ} {r : ℚ} {ℓ_K : K} {h : ℕ} (hh : 4 ≤ h) {t : Fin h → K}
    (htow : IsRationalTower E r ℓ_K h hh t)
    (hli : LinearIndependent ℚ (ratTowerTuple ℓ_K t))
    (hS : ExpFieldSchanuelAt K E (ratTowerTuple ℓ_K t)) :
    (¬ ∃ q : ℚ, t ⟨h - 1, by omega⟩ = (q : K)) ∧
      (∀ N : ℤ, t ⟨h - 1, by omega⟩ ≠ (N : K)) := by
  have htr := schanuelAt_rationalTower_implies_transcendental hh htow hli hS
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    apply htr; rw [hq]; simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) q)
  · intro N hN
    apply htr; rw [hN]; simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (N : ℚ))

/-- Helper: algebraic independence of `u : Fin k → K` together with `ℓ_K ≠ 0` and algebraic
irrational `β` yields `ℚ`-linear independence of `(ℓ_K, β ℓ_K, u 0 ℓ_K, ..., u (k-1) ℓ_K)`. -/
private theorem linIndep_ratTowerPrefix_of_algIndep_tail {K : Type} [Field K] [CharZero K]
    {ℓ_K β : K} (hℓ : ℓ_K ≠ 0) (hβ_alg : IsAlgebraic ℚ β)
    (hβ_irr : ¬ ∃ q : ℚ, (q : K) = β)
    {k : ℕ} {u : Fin k → K} (hu : AlgebraicIndependent ℚ u) :
    LinearIndependent ℚ
      (fun idx : Fin (k + 2) =>
        if _h0 : idx.val = 0 then ℓ_K
        else if _h1 : idx.val = 1 then β * ℓ_K
        else u ⟨idx.val - 2, by omega⟩ * ℓ_K) := by
  let Qb := algebraicClosure ℚ K
  have hu_Qb : AlgebraicIndependent ↥Qb u := hu.extendScalars ↥Qb
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let f : Fin (k + 2) → K := fun idx =>
    if _h0 : idx.val = 0 then ℓ_K
    else if _h1 : idx.val = 1 then β * ℓ_K
    else u ⟨idx.val - 2, by omega⟩ * ℓ_K
  have hsum : (((c 0 : K) + (c 1 : K) * β) + ∑ j : Fin k, (c j.succ.succ : K) * u j) * ℓ_K = 0 := by
    have h1 := hc
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h1
    simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Rat.smul_def] at h1
    have hsum_tail :
        ∑ j : Fin k, (c j.succ.succ : K) * (u j * ℓ_K) =
          (∑ j : Fin k, (c j.succ.succ : K) * u j) * ℓ_K := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hnorm : ((c 0 : K) + (c 1 : K) * β) * ℓ_K +
        ∑ j : Fin k, (c j.succ.succ : K) * (u j * ℓ_K) = 0 := by
      have hs0 : (Fin.succ 0 : Fin (k + 2)) = 1 := rfl
      have htail_simp : ∀ x : Fin k,
          (if _h1 : x.val + 1 + 1 = 1 then β * ℓ_K
            else u ⟨x.val + 1 + 1 - 2, by omega⟩ * ℓ_K) = u x * ℓ_K := by
        intro x
        split_ifs
        · omega
        · exact congrArg (· * ℓ_K) (congrArg u (Fin.ext (by simp)))
      simp only [hs0, htail_simp] at h1
      linear_combination h1
    rw [hsum_tail, ← add_mul] at hnorm
    exact hnorm
  have hlin : ((c 0 : K) + (c 1 : K) * β) + ∑ j : Fin k, (c j.succ.succ : K) * u j = 0 :=
    (mul_eq_zero.mp hsum).resolve_right hℓ
  have hmem01 : (c 0 : K) + (c 1 : K) * β ∈ Qb :=
    Qb.add_mem (SubfieldClass.ratCast_mem Qb (c 0))
      (Qb.mul_mem (SubfieldClass.ratCast_mem Qb (c 1)) (mem_algebraicClosure_iff.mpr hβ_alg))
  let c01_Qb : ↥Qb := ⟨(c 0 : K) + (c 1 : K) * β, hmem01⟩
  let P : MvPolynomial (Fin k) ↥Qb :=
    MvPolynomial.C c01_Qb +
      ∑ j : Fin k, MvPolynomial.C (algebraMap ℚ ↥Qb (c j.succ.succ)) * MvPolynomial.X j
  have hP_eval : MvPolynomial.aeval u P = 0 := by
    simp only [P, map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    exact hlin
  have hP0 : P = 0 := (algebraicIndependent_iff.mp hu_Qb) P hP_eval
  have hc01 : (c 0 : K) + (c 1 : K) * β = 0 := by
    have h0 := congrArg (MvPolynomial.eval (0 : Fin k → ↥Qb)) hP0
    simp only [P, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, map_zero] at h0
    exact congrArg Subtype.val h0
  have hc1 : c 1 = 0 := by
    by_contra h1
    apply hβ_irr
    refine ⟨-(c 0 / c 1), ?_⟩
    have h1K : (c 1 : K) ≠ 0 := Rat.cast_ne_zero.mpr h1
    push_cast; field_simp [h1K]; linear_combination -hc01
  have hc0 : c 0 = 0 := by
    rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hc01
    exact Rat.cast_eq_zero.mp hc01
  have hc_tail : ∀ j : Fin k, c j.succ.succ = 0 := by
    intro j
    have hj := congrArg (MvPolynomial.eval (Pi.single j (1 : ↥Qb))) hP0
    simp only [P, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      map_zero] at hj
    have hc01_eq : c01_Qb = 0 := Subtype.ext (by simpa [c01_Qb] using hc01)
    rw [hc01_eq, zero_add, Finset.sum_eq_single j] at hj
    · simp only [Pi.single_eq_same, mul_one] at hj
      exact (algebraMap ℚ ↥Qb).injective (hj.trans (map_zero _).symm)
    · intro i _ hij
      simp [hij]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  intro idx
  refine Fin.cases hc0 (fun j => Fin.cases hc1 hc_tail j) idx

/-- **Stronger Abstract Positive Side (`ExpFieldSchanuelLe K E (h - 1)` alone suffices):**
In any char-0 exponential field `(K, E)` with `E 0 = 1`, `ExpFieldSchanuelLe K E (h - 1)` implies
that the `(h - 1)`-tuple `ratTowerTuple ℓ_K t` is `ℚ`-linearly independent AND `t_h` is
transcendental over `ℚ` (hence `t_h ∉ ℚ` and `t_h ≠ N`). -/
theorem schanuelLe_refutes_rationalTower {K : Type} [Field K] [CharZero K]
    {E : K → Kˣ} (h0 : E 0 = 1) {r : ℚ} (hr : 1 < r) {ℓ_K : K} {h : ℕ} (hh : 4 ≤ h)
    {t : Fin h → K} (htow : IsRationalTower E r ℓ_K h hh t)
    (hS : ExpFieldSchanuelLe K E (h - 1)) :
    LinearIndependent ℚ (ratTowerTuple ℓ_K t) ∧ Transcendental ℚ (t ⟨h - 1, by omega⟩) := by
  have hℓ_ne : ℓ_K ≠ 0 := by
    rintro rfl
    have h1 := htow.hEℓ
    rw [h0, Units.val_one] at h1
    have hr1 : r = 1 := by exact_mod_cast h1.symm
    linarith
  let genPrefix : ∀ d : ℕ, d + 2 ≤ h → Fin (d + 1) → K := fun d hd j =>
    if hj0 : j.val = 0 then ℓ_K else t ⟨j.val + 1, by omega⟩
  have hgen_ind : ∀ d : ℕ, ∀ hd : d + 2 ≤ h, 1 ≤ d →
      AlgebraicIndependent ℚ (genPrefix d hd) := by
    intro d
    induction d with
    | zero => intro _ h1; omega
    | succ d ih =>
      intro hd _
      by_cases hd0 : d = 0
      · subst hd0
        let u2 : Fin 2 → K := fun idx =>
          if idx.val = 0 then ℓ_K else if idx.val = 1 then t ⟨1, by omega⟩ * ℓ_K else 0
        have hli2 : LinearIndependent ℚ u2 := by
          have h := linIndep_ratTowerPrefix_of_algIndep_tail hℓ_ne htow.ht_one_alg
            htow.ht_one_irr (u := (![] : Fin 0 → K)) algebraicIndependent_empty_type
          convert h using 1
          funext idx; fin_cases idx <;> rfl
        have hge2 := hS 2 (by omega) u2 hli2
        let G := IntermediateField.adjoin ℚ (Set.range (genPrefix 1 hd))
        have hℓ_G : ℓ_K ∈ G := by
          have h0' : genPrefix 1 hd ⟨0, by omega⟩ = ℓ_K := by simp [genPrefix]
          rw [← h0']; exact IntermediateField.subset_adjoin ℚ _ ⟨⟨0, by omega⟩, rfl⟩
        have ht2_G : t ⟨2, by omega⟩ ∈ G := by
          have h1' : genPrefix 1 hd ⟨1, by omega⟩ = t ⟨2, by omega⟩ := by simp [genPrefix]
          rw [← h1']; exact IntermediateField.subset_adjoin ℚ _ ⟨⟨1, by omega⟩, rfl⟩
        have hmemAlg : ∀ z ∈ G, IsAlgebraic ↥G z := fun z hz =>
          isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨z, hz⟩
        have halg2 : ∀ x ∈ Set.range u2 ∪ Set.range (fun i => ((E (u2 i) : Kˣ) : K)),
            IsAlgebraic ↥G x := by
          rintro x (⟨idx, rfl⟩ | ⟨idx, rfl⟩)
          · fin_cases idx
            · exact hmemAlg _ hℓ_G
            · exact (htow.ht_one_alg.tower_top ↥G).mul (hmemAlg _ hℓ_G)
          · fin_cases idx
            · change IsAlgebraic ↥G ((E ℓ_K : Kˣ) : K)
              rw [htow.hEℓ]; exact hmemAlg _ (SubfieldClass.ratCast_mem G r)
            · change IsAlgebraic ↥G ((E (t ⟨1, by omega⟩ * ℓ_K) : Kˣ) : K)
              rw [htow.ht_step 1 le_rfl (by omega)]; exact hmemAlg _ ht2_G
        have hle2 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (genPrefix 1 hd))) ≥
            (2 : Cardinal) := by
          refine hge2.trans ?_
          exact (trdeg_adjoin_le_of_forall_isAlgebraic G halg2)
        exact algIndep_of_le_trdeg_adjoin hle2
      · have hd1 : 1 ≤ d := by omega
        have hd_lt : d + 2 ≤ h := by omega
        have hind_d := ih hd_lt hd1
        let tail : Fin d → K := fun j => genPrefix d hd_lt j.succ
        have htail_ind : AlgebraicIndependent ℚ tail :=
          hind_d.comp Fin.succ (Fin.succ_injective d)
        let u : Fin (d + 2) → K := fun idx =>
          if _h0 : idx.val = 0 then ℓ_K
          else if _h1 : idx.val = 1 then t ⟨1, by omega⟩ * ℓ_K
          else tail ⟨idx.val - 2, by omega⟩ * ℓ_K
        have hli : LinearIndependent ℚ u :=
          linIndep_ratTowerPrefix_of_algIndep_tail hℓ_ne htow.ht_one_alg htow.ht_one_irr htail_ind
        have hge := hS (d + 2) (by omega) u hli
        let G := IntermediateField.adjoin ℚ (Set.range (genPrefix (d + 1) hd))
        have hℓ_G : ℓ_K ∈ G := by
          have h0' : genPrefix (d + 1) hd ⟨0, by omega⟩ = ℓ_K := by simp [genPrefix]
          rw [← h0']; exact IntermediateField.subset_adjoin ℚ _ ⟨⟨0, by omega⟩, rfl⟩
        have ht_ge2_G : ∀ (s : ℕ) (hs2 : 2 ≤ s) (hs : s ≤ d + 2), t ⟨s, by omega⟩ ∈ G := by
          intro s hs2 hs
          have hmem : genPrefix (d + 1) hd ⟨s - 1, by omega⟩ ∈ G :=
            IntermediateField.subset_adjoin ℚ _ ⟨⟨s - 1, by omega⟩, rfl⟩
          have heq : genPrefix (d + 1) hd ⟨s - 1, by omega⟩ = t ⟨s, by omega⟩ := by
            have hne : s - 1 ≠ 0 := by omega
            simp [genPrefix, hne, show s - 1 + 1 = s by omega]
          rwa [← heq]
        have hmemAlg : ∀ z ∈ G, IsAlgebraic ↥G z := fun z hz =>
          isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨z, hz⟩
        have halg_all : ∀ x ∈ Set.range u ∪ Set.range (fun i => ((E (u i) : Kˣ) : K)),
            IsAlgebraic ↥G x := by
          rintro x (⟨⟨k, hk⟩, rfl⟩ | ⟨⟨k, hk⟩, rfl⟩)
          · dsimp only [u]
            split_ifs with hk0 hk1
            · exact hmemAlg _ hℓ_G
            · exact (htow.ht_one_alg.tower_top ↥G).mul (hmemAlg _ hℓ_G)
            · have htail_eq : tail ⟨k - 2, by omega⟩ = t ⟨k, by omega⟩ := by
                dsimp only [tail, genPrefix]
                split_ifs with h0'
                · exfalso; simp at h0'
                · exact congrArg t (Fin.ext (by simp; omega))
              rw [htail_eq]
              exact hmemAlg _ (G.mul_mem (ht_ge2_G k (by omega) (by omega)) hℓ_G)
          · change IsAlgebraic ↥G ((E (u ⟨k, hk⟩) : Kˣ) : K)
            dsimp only [u]
            split_ifs with hk0 hk1
            · rw [htow.hEℓ]
              exact hmemAlg _ (SubfieldClass.ratCast_mem G r)
            · rw [htow.ht_step 1 le_rfl (by omega)]
              exact hmemAlg _ (ht_ge2_G 2 le_rfl (by omega))
            · have htail_eq : tail ⟨k - 2, by omega⟩ = t ⟨k, by omega⟩ := by
                dsimp only [tail, genPrefix]
                split_ifs with h0'
                · exfalso; simp at h0'
                · exact congrArg t (Fin.ext (by simp; omega))
              rw [htail_eq, htow.ht_step k (by omega) (by omega)]
              exact hmemAlg _ (ht_ge2_G (k + 1) (by omega) (by omega))
        have hle : ((d + 2 : ℕ) : Cardinal) ≤
            Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (genPrefix (d + 1) hd))) :=
          hge.trans (trdeg_adjoin_le_of_forall_isAlgebraic G halg_all)
        exact algIndep_of_le_trdeg_adjoin hle
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 4 := ⟨h - 4, by omega⟩
  have hind_top := hgen_ind (m + 1) (by omega) (by omega)
  let tail : Fin (m + 1) → K := fun j => genPrefix (m + 1) (by omega) j.succ
  have htail_ind : AlgebraicIndependent ℚ tail :=
    hind_top.comp Fin.succ (Fin.succ_injective (m + 1))
  have hli_top : LinearIndependent ℚ (ratTowerTuple ℓ_K t) := by
    have h := linIndep_ratTowerPrefix_of_algIndep_tail hℓ_ne htow.ht_one_alg htow.ht_one_irr
      htail_ind
    have hli_eq : ratTowerTuple ℓ_K t =
        (fun idx : Fin (m + 1 + 2) =>
          if _h0 : idx.val = 0 then ℓ_K
          else if _h1 : idx.val = 1 then t ⟨1, by omega⟩ * ℓ_K
          else tail ⟨idx.val - 2, by omega⟩ * ℓ_K) := by
      funext ⟨k, hk⟩
      dsimp only [ratTowerTuple]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hk1 : k = 1
        · subst hk1; simp
        · simp only [hk0, hk1, ↓reduceDIte]
          have htail_eq : tail ⟨k - 2, by omega⟩ = t ⟨k, by omega⟩ := by
            dsimp only [tail, genPrefix]
            split_ifs with h0'
            · exfalso; simp at h0'
            · exact congrArg t (Fin.ext (by simp; omega))
          rw [htail_eq]
    rw [hli_eq]
    exact h
  exact ⟨hli_top, schanuelAt_rationalTower_implies_transcendental (by omega) htow hli_top
    (hS (m + 4 - 1) le_rfl (ratTowerTuple ℓ_K t))⟩

/-- **Concrete `(ℝ, exp)` Positive Side (`n = h - 1` suffices for `^h r`):**
For every `h ≥ 4` and non-integer rational `r > 1`, `RealSchanuelProp (h - 1)` implies that
`ratTowerTuple (Real.log (r : ℝ)) (fun j : Fin h => PiTower.tetration (r : ℝ) (j.val + 1))` is
`ℚ`-linearly independent and `PiTower.tetration (r : ℝ) h` is transcendental over `ℚ` (hence `≠ N`
for every `N : ℤ`). -/
theorem realSchanuelProp_implies_rat_tetration_transcendental {h : ℕ} (hh : 4 ≤ h)
    {r : ℚ} (hr : 1 < r) (hnonint : ¬ ∃ m : ℤ, r = (m : ℚ))
    (hS : RealSchanuelProp (h - 1)) :
    LinearIndependent ℚ
      (ratTowerTuple (Real.log (r : ℝ)) (fun j : Fin h => PiTower.tetration (r : ℝ) (j.val + 1))) ∧
      Transcendental ℚ (PiTower.tetration (r : ℝ) h) ∧
      (∀ N : ℤ, PiTower.tetration (r : ℝ) h ≠ (N : ℝ)) := by
  let E : ℝ → ℝˣ := fun x => Units.mk0 (Real.exp x) (Real.exp_ne_zero x)
  have h0 : E 0 = 1 := by apply Units.ext; simp [E]
  have hr_pos : (0 : ℚ) < r := lt_trans zero_lt_one hr
  have hr_posR : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr_pos
  let t : Fin h → ℝ := fun j => PiTower.tetration (r : ℝ) (j.val + 1)
  have ht1_alg : IsAlgebraic ℚ (t ⟨1, by omega⟩) := by
    change IsAlgebraic ℚ (PiTower.tetration (r : ℝ) 2)
    rw [PiTower.tetration_two]
    exact PiTower.GelfondSchneiderCorollaries.isAlgebraic_rat_rpow_self hr_pos
  have ht1_irr : ¬ ∃ q : ℚ, (q : ℝ) = t ⟨1, by omega⟩ := by
    rintro ⟨q, hq⟩
    have hirr : Irrational ((r : ℝ) ^ (r : ℝ)) :=
      PiTower.GelfondSchneiderCorollaries.t1_1a r hr_pos hnonint
    apply hirr
    refine ⟨q, ?_⟩
    change (q : ℝ) = PiTower.tetration (r : ℝ) 2 at hq
    have : PiTower.tetration (r : ℝ) 2 = (r : ℝ) ^ (r : ℝ) := PiTower.tetration_two _
    linarith [hq]
  let htow : IsRationalTower E r (Real.log (r : ℝ)) h hh t :=
    { hEℓ := by simp [E, Real.exp_log hr_posR]
      ht_zero := by simp [t]
      ht_one_E := by
        change Real.exp ((r : ℝ) * Real.log (r : ℝ)) = PiTower.tetration (r : ℝ) 2
        rw [PiTower.tetration_exp_log hr_posR 1, PiTower.tetration_one]
      ht_one_alg := ht1_alg
      ht_one_irr := ht1_irr
      ht_step := by
        intro j _ hj
        change Real.exp (PiTower.tetration (r : ℝ) (j + 1) * Real.log (r : ℝ)) =
          PiTower.tetration (r : ℝ) (j + 2)
        rw [← PiTower.tetration_exp_log hr_posR (j + 1)] }
  have hSle : ExpFieldSchanuelLe ℝ E (h - 1) := fun n hnk lam hli =>
    realSchanuel_antitone hnk hS lam hli
  obtain ⟨hli, htr⟩ := schanuelLe_refutes_rationalTower h0 hr hh htow hSle
  have htr' : Transcendental ℚ (PiTower.tetration (r : ℝ) h) := by
    have hidx : t ⟨h - 1, by omega⟩ = PiTower.tetration (r : ℝ) h := by
      dsimp only [t]
      exact congrArg (PiTower.tetration (r : ℝ)) (by omega)
    rwa [hidx] at htr
  refine ⟨hli, htr', fun N hN => htr' ?_⟩
  rw [hN]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))

/-- Spanning basis points `y : Fin (m + 4) → R` in `m + 3` variables `X : Fin (m + 3) → R`
for the universal height-`(m + 4)` rational-base barrier (`X 0 = ℓ`, `X 1 = τ`,
`X (u + 2) = t_{u+3}`). -/
private def ratSeedY {R : Type*} [CommRing R] {m : ℕ} (β : R) (X : Fin (m + 3) → R)
    (j : Fin (m + 4)) : R :=
  if j.val = 0 then towerXn X 1
  else if j.val = 1 then towerXn X 0
  else if j.val = 2 then β * towerXn X 0
  else towerXn X (j.val - 1) * towerXn X 0

/-- Exponential values `E (ratSeedY β X j)` in `m + 3` variables. -/
private def ratSeedEv {R : Type*} [CommRing R] {m : ℕ} (r_val N_val : R) (X : Fin (m + 3) → R)
    (j : Fin (m + 4)) : R :=
  if j.val = 0 then 1
  else if j.val = 1 then r_val
  else if j.val = m + 3 then N_val
  else towerXn X j.val

private theorem ratSeedY_map {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) {m : ℕ} (β : R) (X : Fin (m + 3) → R) (j : Fin (m + 4)) :
    f (ratSeedY β X j) = ratSeedY (f β) (fun r => f (X r)) j := by
  unfold ratSeedY; split_ifs <;> simp [towerXn_map]

private theorem ratSeedEv_map {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) {m : ℕ} (r_val N_val : R) (X : Fin (m + 3) → R)
    (j : Fin (m + 4)) :
    f (ratSeedEv r_val N_val X j) = ratSeedEv (f r_val) (f N_val) (fun r => f (X r)) j := by
  unfold ratSeedEv; split_ifs <;> simp [towerXn_map]

private noncomputable def ratSeedXF (B : Type) [Field B] (m : ℕ) :
    Fin (m + 3) → FracN (m + 3) B :=
  towerXF B (m + 1)

private noncomputable def ratSeedAlpha {B : Type} [Field B] {m : ℕ}
    (bF : FracN (m + 3) B) (v : Fin (m + 3) → FracN (m + 3) B) (j : Fin (m + 4)) :
    FracN (m + 3) B :=
  if j.val = 0 then towerXn v 1
  else if j.val = 1 then towerXn v 0
  else if j.val = 2 then bF * towerXn v 0
  else towerXn (ratSeedXF B m) (j.val - 1) * towerXn v 0 +
    towerXn (ratSeedXF B m) 0 * towerXn v (j.val - 1)

private noncomputable def ratSeedBeta {B : Type} [Field B] {m : ℕ}
    (v : Fin (m + 3) → FracN (m + 3) B) (j : Fin (m + 4)) : FracN (m + 3) B :=
  if j.val = 0 then 0
  else if j.val = 1 then 0
  else if j.val = m + 3 then 0
  else towerXn v j.val / towerXn (ratSeedXF B m) j.val

private theorem dirDerivN_ratSeedY {B : Type} [Field B] {m : ℕ} (βB : B)
    (v : Fin (m + 3) → FracN (m + 3) B) (j : Fin (m + 4)) :
    dirDerivN v (ratSeedY (algebraMap B (FracN (m + 3) B) βB) (ratSeedXF B m) j) =
      ratSeedAlpha (algebraMap B (FracN (m + 3) B) βB) v j := by
  unfold ratSeedY ratSeedAlpha
  simp only [ratSeedXF]
  split_ifs
  · exact dirDerivN_Xn v 1
  · exact dirDerivN_Xn v 0
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, dirDerivN_algebraMap, mul_zero,
      dirDerivN_Xn, add_zero]
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, dirDerivN_Xn, dirDerivN_Xn]

private theorem ratSeedEv_ne_zero {B : Type} [Field B] [CharZero B] {m : ℕ}
    {r : ℚ} (hr : r ≠ 0) {N : ℤ} (hN : N ≠ 0) (j : Fin (m + 4)) :
    ratSeedEv (r : FracN (m + 3) B) (N : FracN (m + 3) B) (ratSeedXF B m) j ≠ 0 := by
  unfold ratSeedEv
  split_ifs with h0 h1 h2
  · exact one_ne_zero
  · exact Rat.cast_ne_zero.mpr hr
  · exact Int.cast_ne_zero.mpr hN
  · rw [towerXn_of_lt _ (by omega)]
    exact towerXF_ne_zero _

private theorem dirDerivN_ratSeedEv_div {B : Type} [Field B] {m : ℕ} (r : ℚ) (N : ℤ)
    (v : Fin (m + 3) → FracN (m + 3) B) (j : Fin (m + 4)) :
    dirDerivN v (ratSeedEv (r : FracN (m + 3) B) (N : FracN (m + 3) B) (ratSeedXF B m) j) /
        ratSeedEv (r : FracN (m + 3) B) (N : FracN (m + 3) B) (ratSeedXF B m) j =
      ratSeedBeta v j := by
  unfold ratSeedEv ratSeedBeta
  split_ifs
  · rw [Derivation.map_one_eq_zero, zero_div]
  · have : (r : FracN (m + 3) B) = algebraMap B (FracN (m + 3) B) (r : B) := by simp
    rw [this, dirDerivN_algebraMap, zero_div]
  · rw [dirDerivN_intCast, zero_div]
  · rw [ratSeedXF, dirDerivN_Xn]

private noncomputable def ratSeedF {B : Type} [Field B] {m : ℕ} (βB : B)
    {k : ℕ} (a : Fin k → Fin (m + 4) → ℤ) (s : Fin k) : FracN (m + 3) B :=
  ∑ j, (a s j : FracN (m + 3) B) *
    ratSeedY (algebraMap B (FracN (m + 3) B) βB) (ratSeedXF B m) j

private noncomputable def ratSeedG {B : Type} [Field B] {m : ℕ} (r : ℚ) (N : ℤ)
    {k : ℕ} (a : Fin k → Fin (m + 4) → ℤ) (s : Fin k) : FracN (m + 3) B :=
  ∏ j, (ratSeedEv (r : FracN (m + 3) B) (N : FracN (m + 3) B) (ratSeedXF B m) j) ^ (a s j)

private theorem dirDerivN_ratSeedF {B : Type} [Field B] {m : ℕ} (βB : B)
    {k : ℕ} (a : Fin k → Fin (m + 4) → ℤ) (s : Fin k)
    (v : Fin (m + 3) → FracN (m + 3) B) :
    dirDerivN v (ratSeedF βB a s) =
      ∑ j, (a s j : FracN (m + 3) B) *
        ratSeedAlpha (algebraMap B (FracN (m + 3) B) βB) v j := by
  unfold ratSeedF
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, dirDerivN_intCast, mul_zero, add_zero,
    dirDerivN_ratSeedY]

private theorem dirDerivN_ratSeedG {B : Type} [Field B] [CharZero B] {m : ℕ}
    {r : ℚ} (hr : r ≠ 0) {N : ℤ} (hN : N ≠ 0) {k : ℕ} (a : Fin k → Fin (m + 4) → ℤ) (s : Fin k)
    (v : Fin (m + 3) → FracN (m + 3) B) :
    dirDerivN v (ratSeedG (B := B) r N a s) =
      ratSeedG r N a s * ∑ j, (a s j : FracN (m + 3) B) * ratSeedBeta v j := by
  unfold ratSeedG
  rw [derivation_prod_zpow _ _ (ratSeedEv_ne_zero hr hN)]
  simp only [dirDerivN_ratSeedEv_div]

private theorem ratSeedG_ne_zero {B : Type} [Field B] [CharZero B] {m : ℕ}
    {r : ℚ} (hr : r ≠ 0) {N : ℤ} (hN : N ≠ 0) {k : ℕ} (a : Fin k → Fin (m + 4) → ℤ)
    (s : Fin k) :
    ratSeedG (B := B) (m := m) r N a s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (ratSeedEv_ne_zero hr hN j)

/-- **Generic rational-tower Jacobian rank (`m + 3` variables, `m + 4` basis points):**
For any `k < m + 4` independent rational rows `q` with `k = m + 3 → ∃ s, q s 0 ≠ 0`, the `2k`
functions `ratSeedF` and `ratSeedG` have Jacobian rank `≥ k`. -/
private theorem ratSeed_jacobian_rank_ge {B : Type} [Field B] [CharZero B] {m : ℕ}
    {βB : B} (hβ : ∀ c : ℚ, (c : B) ≠ βB)
    {r : ℚ} (hr : r ≠ 0) {N : ℤ} (hN : N ≠ 0)
    {k : ℕ} (hk : k < m + 4) (q : Fin k → Fin (m + 4) → ℚ) (hq : LinearIndependent ℚ q)
    (hT : k = m + 3 → ∃ s, q s 0 ≠ 0)
    (mm : ℕ) (hm : 0 < mm) (a : Fin k → Fin (m + 4) → ℤ)
    (ha : ∀ s j, (a s j : ℚ) = (mm : ℚ) * q s j) :
    k ≤ Module.finrank (FracN (m + 3) B)
      (Submodule.span (FracN (m + 3) B)
        (Set.range fun idx : Fin (k + k) => fun u : Fin (m + 3) =>
          pderivFracN u
            (Fin.append (ratSeedF (m := m) βB a) (ratSeedG (B := B) (m := m) r N a) idx))) := by
  classical
  let Frac := FracN (m + 3) B
  let X : Fin (m + 3) → Frac := ratSeedXF B m
  let bF : Frac := algebraMap B Frac βB
  let F_fn : Fin k → Frac := ratSeedF (m := m) βB a
  let G_fn : Fin k → Frac := ratSeedG (B := B) (m := m) r N a
  let h_all : Fin (k + k) → Frac := Fin.append F_fn G_fn
  have hX_ne : ∀ u : Fin (m + 3), X u ≠ 0 := towerXF_ne_zero
  have hm_ne : (mm : Frac) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hG_ne : ∀ s : Fin k, G_fn s ≠ 0 := ratSeedG_ne_zero hr hN a
  let α_lin : (Fin (m + 3) → Frac) →ₗ[Frac] (Fin (m + 4) → Frac) :=
    { toFun := fun v => ratSeedAlpha bF v
      map_add' := fun u v => by
        funext j; simp only [ratSeedAlpha, Pi.add_apply, towerXn_add]; split_ifs <;> ring
      map_smul' := fun c v => by
        funext j; simp only [ratSeedAlpha, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          towerXn_smul]; split_ifs <;> ring }
  let β_lin : (Fin (m + 3) → Frac) →ₗ[Frac] (Fin (m + 4) → Frac) :=
    { toFun := fun v => ratSeedBeta v
      map_add' := fun u v => by
        funext j; simp only [ratSeedBeta, Pi.add_apply, towerXn_add]; split_ifs <;> simp [add_div]
      map_smul' := fun c v => by
        funext j; simp only [ratSeedBeta, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          towerXn_smul]; split_ifs <;> simp [mul_div_assoc] }
  have hα_apply : ∀ v j, α_lin v j = ratSeedAlpha bF v j := fun _ _ => rfl
  have hβ_apply : ∀ v j, β_lin v j = ratSeedBeta v j := fun _ _ => rfl
  have hα0 : ∀ v, α_lin v 0 = v 1 := fun v => by simp [hα_apply, ratSeedAlpha, towerXn]
  have hα1 : ∀ v, α_lin v 1 = v 0 := fun v => by simp [hα_apply, ratSeedAlpha, towerXn]
  have hα2 : ∀ v, α_lin v 2 = bF * v 0 := fun v => by
    have h2mod : 2 % (m + 4) = 2 := Nat.mod_eq_of_lt (by omega)
    simp [hα_apply, ratSeedAlpha, h2mod, towerXn]
  have hα_succ : ∀ (v : Fin (m + 3) → Frac) (t : ℕ) (ht : t + 3 < m + 4),
      α_lin v ⟨t + 3, ht⟩ = X ⟨t + 2, by omega⟩ * v 0 + X 0 * v ⟨t + 2, by omega⟩ := by
    intro v t ht
    simp only [hα_apply, ratSeedAlpha]
    simp [towerXn, show t + 2 < m + 3 by omega, X]
  have hβ_mid : ∀ (t : ℕ) (ht : t + 2 < m + 3) (v : Fin (m + 3) → Frac),
      β_lin v ⟨t + 2, by omega⟩ = v ⟨t + 2, ht⟩ / X ⟨t + 2, ht⟩ := by
    intro t ht v
    rw [hβ_apply]
    unfold ratSeedBeta
    simp only [show t + 2 ≠ 0 by omega, ↓reduceIte, show t + 2 ≠ 1 by omega,
      show t + 2 ≠ m + 3 by omega, towerXn, ht, X, ↓reduceDIte]
  have hα_inj : Function.Injective α_lin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv1 : v 1 = 0 := by rw [← hα0 v, hv]; rfl
    have hv0 : v 0 = 0 := by rw [← hα1 v, hv]; rfl
    funext u
    rcases u with ⟨u, hu⟩
    match u, hu with
    | 0, _ => exact hv0
    | 1, _ => exact hv1
    | t + 2, hu =>
      have h3 := hα_succ v t (by omega)
      rw [hv, hv0, mul_zero, zero_add] at h3
      exact (mul_eq_zero.mp h3.symm).resolve_left (hX_ne 0)
  let M : Matrix (Fin (k + k)) (Fin (m + 3)) Frac :=
    Matrix.of fun idx u => pderivFracN u (h_all idx)
  let N_ker : Submodule Frac (Fin (m + 3) → Frac) := LinearMap.ker M.mulVecLin
  obtain ⟨hfin_UQ, hfin_UK, hUK_span⟩ :=
    ratN_kernel_base_change (K := Frac) (dd := m + 4) q hq
  let U_Q : Submodule ℚ (Fin (m + 4) → ℚ) := LinearMap.ker (Matrix.mulVecLin (Matrix.of q))
  let U_K : Submodule Frac (Fin (m + 4) → Frac) :=
    LinearMap.ker (Matrix.mulVecLin (Matrix.of fun s j => (q s j : Frac)))
  have ha_F : ∀ s j, (a s j : Frac) = (mm : Frac) * (q s j : Frac) := by
    intro s j; exact_mod_cast ha s j
  have hMv : ∀ v idx, M.mulVec v idx = dirDerivN v (h_all idx) := by
    intro v idx
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, dirDerivN_apply]
    exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  have hN_ker_iff : ∀ v : Fin (m + 3) → Frac, v ∈ N_ker ↔ α_lin v ∈ U_K ∧ β_lin v ∈ U_K := by
    intro v
    have hF_dot : ∀ s : Fin k,
        (M.mulVec v) (Fin.castAdd k s) =
          (mm : Frac) * ∑ j : Fin (m + 4), (q s j : Frac) * α_lin v j := by
      intro s
      rw [hMv, show h_all (Fin.castAdd k s) = F_fn s from Fin.append_left F_fn G_fn s,
        dirDerivN_ratSeedF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ha_F, hα_apply]; ring
    have hG_dot : ∀ s : Fin k,
        (M.mulVec v) (Fin.natAdd k s) =
          G_fn s * (mm : Frac) * ∑ j : Fin (m + 4), (q s j : Frac) * β_lin v j := by
      intro s
      rw [hMv, show h_all (Fin.natAdd k s) = G_fn s from Fin.append_right F_fn G_fn s,
        dirDerivN_ratSeedG hr hN, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ha_F, hβ_apply]; ring
    constructor
    · intro hv
      rw [LinearMap.mem_ker] at hv
      constructor
      · rw [LinearMap.mem_ker]; funext s
        have h0 := congrFun hv (Fin.castAdd k s)
        change (M.mulVec v) (Fin.castAdd k s) = 0 at h0
        rw [hF_dot s] at h0
        exact (mul_eq_zero.mp h0).resolve_left hm_ne
      · rw [LinearMap.mem_ker]; funext s
        have h0 := congrFun hv (Fin.natAdd k s)
        change (M.mulVec v) (Fin.natAdd k s) = 0 at h0
        rw [hG_dot s] at h0
        exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (hG_ne s) hm_ne)
    · rintro ⟨hαU, hβU⟩
      rw [LinearMap.mem_ker]; funext idx
      refine Fin.addCases ?_ ?_ idx
      · intro s; change (M.mulVec v) (Fin.castAdd k s) = 0
        rw [hF_dot s]
        have h0 := congrFun (LinearMap.mem_ker.mp hαU) s
        change (∑ j : Fin (m + 4), (q s j : Frac) * α_lin v j) = 0 at h0
        rw [h0, mul_zero]
      · intro s; change (M.mulVec v) (Fin.natAdd k s) = 0
        rw [hG_dot s]
        have h0 := congrFun (LinearMap.mem_ker.mp hβU) s
        change (∑ j : Fin (m + 4), (q s j : Frac) * β_lin v j) = 0 at h0
        rw [h0, mul_zero]
  have hmap_le : N_ker.map α_lin ≤ U_K := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hN_ker_iff v).mp hv |>.1
  have hfin_map : Module.finrank Frac (N_ker.map α_lin) = Module.finrank Frac N_ker := by
    rw [← LinearMap.range_domRestrict]
    exact (LinearEquiv.ofInjective (α_lin.domRestrict N_ker)
      (fun a b h => Subtype.ext (hα_inj h))).finrank_eq.symm
  have hker_le : Module.finrank Frac N_ker ≤ m + 4 - k := by
    rw [← hfin_map, ← hfin_UK]
    exact Submodule.finrank_mono hmap_le
  have hker_lt : Module.finrank Frac N_ker < m + 4 - k := by
    by_contra hnot_lt
    have hker_eq : Module.finrank Frac N_ker = m + 4 - k := by omega
    have hmap_eq : N_ker.map α_lin = U_K :=
      Submodule.eq_of_le_of_finrank_eq hmap_le (by rw [hfin_map, hker_eq, hfin_UK])
    have hex_v : ∀ x ∈ U_Q, ∃ v ∈ N_ker, α_lin v = (fun j => (x j : Frac)) := by
      intro x hx
      have hxK : (fun j => (x j : Frac)) ∈ U_K := by
        change (fun j => (x j : Frac)) ∈
          LinearMap.ker (Matrix.mulVecLin (Matrix.of fun s j => (q s j : Frac)))
        rw [hUK_span]
        exact Submodule.subset_span ⟨x, hx, rfl⟩
      rw [← hmap_eq] at hxK
      exact hxK
    have hβ_aux : ∀ y z : ℚ, bF * (y : Frac) = (z : Frac) → y = 0 ∧ z = 0 := by
      intro y z hyz
      have hB : βB * (y : B) = (z : B) := by
        apply (algebraMap B Frac).injective
        rw [map_mul, map_ratCast, map_ratCast]
        exact hyz
      have hy : y = 0 := by
        by_contra hy0
        have hyB : (y : B) ≠ 0 := Rat.cast_ne_zero.mpr hy0
        apply hβ (z / y)
        rw [Rat.cast_div, ← hB]
        field_simp
      refine ⟨hy, ?_⟩
      rw [hy, Rat.cast_zero, mul_zero] at hB
      exact Rat.cast_eq_zero.mp hB.symm
    have hstep1_Q : ∀ x ∈ U_Q, x 1 = 0 ∧ x 2 = 0 := by
      intro x hx
      obtain ⟨v, _, hv⟩ := hex_v x hx
      have h1 : v 0 = (x 1 : Frac) := by rw [← hα1 v, hv]
      have h2 : bF * v 0 = (x 2 : Frac) := by rw [← hα2 v, hv]
      rw [h1] at h2
      exact hβ_aux _ _ h2
    have hUK_coord : ∀ j : Fin (m + 4), (∀ x ∈ U_Q, x j = 0) → ∀ z ∈ U_K, z j = 0 := by
      intro j hj z hz
      change z ∈ LinearMap.ker (Matrix.mulVecLin (Matrix.of fun s j => (q s j : Frac))) at hz
      rw [hUK_span] at hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨x, hx, rfl⟩; simp [hj x hx]
      · simp
      · intro u v _ _ hu hv; simp [hu, hv]
      · intro c u _ hu; simp [hu]
    have e2 : (2 : Fin (m + 4)) = ⟨2, by omega⟩ := rfl
    have hind : ∀ (t : ℕ) (ht : t + 2 < m + 4), ∀ x ∈ U_Q, x ⟨t + 2, ht⟩ = 0 := by
      intro t
      induction t with
      | zero =>
        intro ht x hx
        have := (hstep1_Q x hx).2
        rwa [e2] at this
      | succ t ih =>
        intro ht x hx
        obtain ⟨v, hv_ker, hv⟩ := hex_v x hx
        have h1 : v 0 = 0 := by
          have := hα1 v
          rw [hv] at this
          have h11 := (hstep1_Q x hx).1
          rw [← this]; simp [h11]
        have hβz := hUK_coord ⟨t + 2, by omega⟩ (ih (by omega)) (β_lin v)
          ((hN_ker_iff v).mp hv_ker).2
        rw [hβ_mid t (by omega) v] at hβz
        have hvt : v ⟨t + 2, by omega⟩ = 0 :=
          (div_eq_zero_iff.mp hβz).resolve_right (hX_ne _)
        have h3 := hα_succ v t (by omega)
        rw [hv, h1, hvt, mul_zero, mul_zero, add_zero] at h3
        exact Rat.cast_eq_zero.mp h3
    have hUQ_le : Module.finrank ℚ U_Q ≤ 1 := by
      let π : U_Q →ₗ[ℚ] ℚ :=
        (LinearMap.proj (R := ℚ) (φ := fun _ : Fin (m + 4) => ℚ) 0).comp U_Q.subtype
      have hπ : Function.Injective π := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        have h0 : (x : Fin (m + 4) → ℚ) 0 = 0 := hx
        apply Subtype.ext
        funext j
        rcases j with ⟨j, hj⟩
        match j, hj with
        | 0, _ => exact h0
        | 1, _ => exact (hstep1_Q x x.2).1
        | t + 2, hj => exact hind t hj x x.2
      have h := LinearMap.finrank_le_finrank_of_injective hπ
      rwa [Module.finrank_self] at h
    change Module.finrank ℚ U_Q = m + 4 - k at hfin_UQ
    have hk_eq : k = m + 3 := by omega
    obtain ⟨s, hs⟩ := hT hk_eq
    have hpos : 0 < Module.finrank ℚ U_Q := by omega
    obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hx0 : (x : Fin (m + 4) → ℚ) 0 ≠ 0 := by
      intro h0
      apply hx
      apply Subtype.ext
      funext j
      rcases j with ⟨j, hj⟩
      match j, hj with
      | 0, _ => exact h0
      | 1, _ => exact (hstep1_Q x x.2).1
      | t + 2, hj => exact hind t hj x x.2
    have hdot : q s 0 * (x : Fin (m + 4) → ℚ) 0 = 0 := by
      have h := congrFun (LinearMap.mem_ker.mp x.2) s
      change (∑ j : Fin (m + 4), q s j * (x : Fin (m + 4) → ℚ) j) = 0 at h
      rw [Fin.sum_univ_succ] at h
      have htail0 : ∑ j : Fin (m + 3), q s j.succ * (x : Fin (m + 4) → ℚ) j.succ = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rcases j with ⟨j, hj⟩
        match j, hj with
        | 0, _ =>
          have h1 := (hstep1_Q x x.2).1
          simp [Fin.succ, h1]
        | t + 1, hj =>
          have h2 := hind t (by omega) x x.2
          have hidx : (⟨t + 1, hj⟩ : Fin (m + 3)).succ = ⟨t + 2, by omega⟩ := rfl
          rw [hidx, h2, mul_zero]
      rw [htail0, add_zero] at h
      exact h
    exact hs ((mul_eq_zero.mp hdot).resolve_right hx0)
  have hrank_M : m + 3 - Module.finrank Frac N_ker = M.rank := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fin_fun] at h
    change Module.finrank Frac (LinearMap.range M.mulVecLin) +
      Module.finrank Frac N_ker = m + 3 at h
    dsimp only [Matrix.rank]
    omega
  have hrow_eq : Module.finrank Frac
      (Submodule.span Frac
        (Set.range fun idx : Fin (k + k) => fun u : Fin (m + 3) => pderivFracN u (h_all idx))) =
        M.rank := by
    have hspan_eq_range : Submodule.span Frac
        (Set.range fun idx : Fin (k + k) => fun u : Fin (m + 3) => pderivFracN u (h_all idx)) =
        LinearMap.range Mᵀ.mulVecLin := by
      ext w
      simp only [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        funext u
        simp only [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun idx _ => mul_comm _ _
      · rintro ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        funext u
        simp only [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun idx _ => mul_comm _ _
    rw [hspan_eq_range]
    exact Matrix.rank_transpose M
  change k ≤ Module.finrank Frac
      (Submodule.span Frac
        (Set.range fun idx : Fin (k + k) => fun u : Fin (m + 3) => pderivFracN u (h_all idx)))
  omega

private theorem ratSeed_trdeg_of_lift {B Ω : Type} [Field B] [CharZero B] [Field Ω] [Algebra B Ω]
    {m : ℕ} (φ : FracN (m + 3) B →ₐ[B] Ω)
    {βB : B} (hβ : ∀ c : ℚ, (c : B) ≠ βB)
    {r : ℚ} (hr : r ≠ 0) {N : ℤ} (hN : N ≠ 0)
    {k : ℕ} (hk : k < m + 4) (q : Fin k → Fin (m + 4) → ℚ) (hq : LinearIndependent ℚ q)
    (hT : k = m + 3 → ∃ s, q s 0 ≠ 0)
    (mm : ℕ) (hm : 0 < mm) (a : Fin k → Fin (m + 4) → ℤ)
    (ha : ∀ s j, (a s j : ℚ) = (mm : ℚ) * q s j)
    (L_W : IntermediateField B Ω)
    (hφ_F : ∀ s : Fin k, φ (ratSeedF (m := m) βB a s) ∈ L_W)
    (hφ_G : ∀ s : Fin k, φ (ratSeedG (B := B) (m := m) r N a s) ∈ L_W) :
    (k : Cardinal) ≤ Algebra.trdeg B ↥L_W := by
  let h_all : Fin (k + k) → FracN (m + 3) B :=
    Fin.append (ratSeedF (m := m) βB a) (ratSeedG (B := B) (m := m) r N a)
  have hjac_k := ratSeed_jacobian_rank_ge hβ hr hN hk q hq hT mm hm a ha
  let Kh_frac : IntermediateField B (FracN (m + 3) B) := IntermediateField.adjoin B (Set.range h_all)
  have htr_frac : (k : Cardinal) ≤ Algebra.trdeg B ↥Kh_frac :=
    (Nat.cast_le.mpr hjac_k).trans (jacobianN_rank_le_trdeg h_all)
  have hmap_le : Kh_frac.map φ ≤ L_W := by
    rintro _ ⟨x, hx, rfl⟩
    have hsub : Kh_frac ≤ L_W.comap φ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨idx, rfl⟩
      change φ (h_all idx) ∈ L_W
      refine Fin.addCases ?_ ?_ idx
      · intro s
        rw [show h_all (Fin.castAdd k s) = ratSeedF (m := m) βB a s from Fin.append_left _ _ s]
        exact hφ_F s
      · intro s
        rw [show h_all (Fin.natAdd k s) = ratSeedG (B := B) (m := m) r N a s from
          Fin.append_right _ _ s]
        exact hφ_G s
    exact hsub hx
  let ψ : ↥Kh_frac →ₐ[B] ↥L_W :=
    (IntermediateField.inclusion hmap_le).comp (Kh_frac.equivMap φ).toAlgHom
  have hψ_inj : Function.Injective ψ :=
    (IntermediateField.inclusion_injective hmap_le).comp (Kh_frac.equivMap φ).injective
  exact htr_frac.trans (trdeg_le_of_injective ψ hψ_inj)

/-- `ℚ`-linear independence of `ratSeedY βC gen` when `gen` is algebraically independent over
`algCl ⊥` and `βC ∈ algCl ⊥ \ ℚ`. -/
private theorem linearIndependent_ratSeedY {m : ℕ} {gen : Fin (m + 3) → ℂ}
    (hgen : AlgebraicIndependent ↥(algCl (⊥ : IntermediateField ℚ ℂ)) gen)
    {βC : ℂ} (hβ_B₀ : βC ∈ algCl (⊥ : IntermediateField ℚ ℂ))
    (hβ_irr : ∀ c : ℚ, (c : ℂ) ≠ βC) :
    LinearIndependent ℚ (ratSeedY βC gen) := by
  classical
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  let βB : ↥B₀ := ⟨βC, hβ_B₀⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let P : MvPolynomial (Fin (m + 3)) ↥B₀ :=
    ∑ j, MvPolynomial.C (c j : ↥B₀) * ratSeedY (MvPolynomial.C βB) MvPolynomial.X j
  have hP_eval : MvPolynomial.aeval gen P = 0 := by
    have h1 : MvPolynomial.aeval gen P = ∑ j, (c j : ℂ) * ratSeedY βC gen j := by
      simp only [P, map_sum, map_mul, MvPolynomial.aeval_C]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ratSeedY_map]
      simp [βB]
    rw [h1, ← hc]
    simp [Rat.smul_def]
  have hP0 : P = 0 := (algebraicIndependent_iff.mp hgen) P hP_eval
  have hev : ∀ x : Fin (m + 3) → ↥B₀, ∑ j, (c j : ↥B₀) * ratSeedY βB x j = 0 := by
    intro x
    have h := congrArg (MvPolynomial.eval x) hP0
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, map_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ratSeedY_map]
    simp
  have hc_cast : ∀ j, (c j : ↥B₀) = 0 → c j = 0 := fun j h => by exact_mod_cast h
  have hc0 : c 0 = 0 := by
    have h := hev (towerPt (m + 3) 1 1)
    rw [Finset.sum_eq_single (0 : Fin (m + 4))] at h
    · apply hc_cast
      simpa [ratSeedY, towerXn_towerPt] using h
    · intro j _ hj
      obtain ⟨jv, hjv⟩ := j
      have hj0 : jv ≠ 0 := fun h' => hj (Fin.ext h')
      clear hj
      simp only [ratSeedY, towerXn_towerPt]
      split_ifs <;> simp_all
    · simp
  have h12 : (c 1 : ↥B₀) + (c 2 : ↥B₀) * βB = 0 := by
    have h := hev (towerPt (m + 3) 0 0)
    have hkill : ∀ j : Fin (m + 4), j ≠ 1 → j ≠ 2 → (c j : ↥B₀) *
        ratSeedY βB (towerPt (m + 3) 0 0) j = 0 := by
      intro j hj1 hj2
      obtain ⟨jv, hjv⟩ := j
      have hjv1 : jv ≠ 1 := fun h' => hj1 (Fin.ext h')
      have hjv2 : jv ≠ 2 := fun h' => hj2 (Fin.ext h')
      simp only [ratSeedY, towerXn_towerPt]
      split_ifs <;> simp_all; omega
    have h1mod : 1 % (m + 4) = 1 := Nat.mod_eq_of_lt (by omega)
    have h2mod : 2 % (m + 4) = 2 := Nat.mod_eq_of_lt (by omega)
    have h21 : (2 : Fin (m + 4)) ≠ 1 := by
      intro h21eq
      have hv := congrArg Fin.val h21eq
      simp [h1mod, h2mod] at hv
    have hsum12 : ∑ j : Fin (m + 4), (c j : ↥B₀) * ratSeedY βB (towerPt (m + 3) 0 0) j =
        (c 1 : ↥B₀) * ratSeedY βB (towerPt (m + 3) 0 0) 1 +
          (c 2 : ↥B₀) * ratSeedY βB (towerPt (m + 3) 0 0) 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin (m + 4)))]
      rw [← Finset.add_sum_erase (Finset.univ.erase 1) _
        (Finset.mem_erase.mpr ⟨h21, Finset.mem_univ (2 : Fin (m + 4))⟩)]
      have hz : ∑ j ∈ (Finset.univ.erase (1 : Fin (m + 4))).erase 2,
          (c j : ↥B₀) * ratSeedY βB (towerPt (m + 3) 0 0) j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj2 := (Finset.mem_erase.mp hj).1
        have hj1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        exact hkill j hj1 hj2
      rw [hz, add_zero]
    rw [hsum12] at h
    simpa [ratSeedY, Fin.val_ofNat, h1mod, h2mod, towerXn_towerPt, mul_comm, mul_assoc] using h
  have h12C : (c 1 : ℂ) + (c 2 : ℂ) * βC = 0 := congrArg Subtype.val h12
  have hc2 : c 2 = 0 := by
    by_contra h2
    apply hβ_irr (-(c 1) / c 2)
    have h2C : (c 2 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr h2
    push_cast; field_simp; linear_combination -h12C
  have hc1 : c 1 = 0 := by
    rw [hc2, Rat.cast_zero, zero_mul, add_zero] at h12C
    exact Rat.cast_eq_zero.mp h12C
  have hcr : ∀ (u : ℕ) (hu : u + 3 < m + 4), c ⟨u + 3, hu⟩ = 0 := by
    intro u hu
    have h := hev (towerPt (m + 3) 0 (u + 2))
    rw [Finset.sum_eq_single (⟨u + 3, hu⟩ : Fin (m + 4))] at h
    · apply hc_cast
      simpa [ratSeedY, towerXn_towerPt, show u + 2 < m + 3 by omega] using h
    · intro j _ hj
      obtain ⟨jv, hjv⟩ := j
      have hju : jv ≠ u + 3 := fun h' => hj (Fin.ext h')
      clear hj
      by_cases hj0 : jv = 0
      · subst hj0
        rw [show (⟨0, hjv⟩ : Fin (m + 4)) = 0 from rfl, hc0]; simp
      by_cases hj1 : jv = 1
      · subst hj1
        rw [show (⟨1, hjv⟩ : Fin (m + 4)) = 1 from rfl, hc1]; simp
      by_cases hj2 : jv = 2
      · subst hj2
        rw [show (⟨2, hjv⟩ : Fin (m + 4)) = 2 from rfl, hc2]; simp
      simp only [ratSeedY, towerXn_towerPt, hj0, hj1, hj2, ite_false]
      split_ifs <;> simp_all; omega
    · simp
  intro j
  rcases j with ⟨j, hj⟩
  match j, hj with
  | 0, _ => exact hc0
  | 1, _ => exact hc1
  | 2, _ => exact hc2
  | u + 3, hu => exact hcr u hu

/-- **Cyclic-kernel height-`(m + 4)` rational-base seed (`r > 1`, `r ∉ ℤ`, `N ≥ 2`):**
Constructs a countable relatively algebraically closed partial exponential subfield `P₀` of `ℂ`
realizing `E(ℓ) = r`, `E(r ℓ) = β = r^r`, `E(β ℓ) = t_3`, ..., `E(t_{m+3} ℓ) = N` with exact
cyclic kernel `ker P₀.E = gen 1 * ℤ`. -/
private theorem exists_rat_tower_seed_cyclic (m : ℕ) (r : ℚ) (hr : 1 < r)
    (hnonint : ¬ ∃ z : ℤ, r = (z : ℚ)) (N : ℤ) (hN : 2 ≤ N) :
    ∃ (gen : Fin (m + 3) → ℂ) (βC : ℂ) (P₀ : PartialExpSubfield)
      (hy : ∀ j, ratSeedY βC gen j ∈ P₀.D),
      AlgebraicIndependent ↥(algCl (⊥ : IntermediateField ℚ ℂ)) gen ∧
      P₀.F = algCl (IntermediateField.adjoin ℚ (Set.range gen)) ∧
      βC = qPow (r : ℂ) r ∧
      βC ∈ algCl (⊥ : IntermediateField ℚ ℂ) ∧
      (∀ c : ℚ, (c : ℂ) ≠ βC) ∧
      LinearIndependent ℚ (ratSeedY βC gen) ∧
      P₀.D = Submodule.span ℚ (Set.range (ratSeedY βC gen)) ∧
      (∀ j, ((P₀.E ⟨_, hy j⟩ : ℂˣ) : ℂ) = ratSeedEv (r : ℂ) (N : ℂ) gen j) ∧
      (∀ hrℓ : (r : ℂ) * gen 0 ∈ P₀.D, ((P₀.E ⟨(r : ℂ) * gen 0, hrℓ⟩ : ℂˣ) : ℂ) = βC) ∧
      (∀ d : P₀.D, P₀.E d = 1 ↔ ∃ k : ℤ, (d : ℂ) = (k : ℂ) * gen 1) := by
  classical
  obtain ⟨gen, hgen⟩ := exists_algebraicIndependent_algCl_bot (m + 3)
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  have hB₀_rel : ∀ z : ℂ, IsAlgebraic ↥B₀ z → z ∈ B₀ := algCl_relAlgClosed ⊥
  let Ω_sub : IntermediateField ℚ ℂ := algCl (IntermediateField.adjoin ℚ (Set.range gen))
  have hΩ_count : Countable ↥Ω_sub := by
    have : Countable ↥(IntermediateField.adjoin ℚ (Set.range gen)) :=
      countable_adjoin_rat (Set.countable_range gen)
    exact countable_algCl _
  have hΩ_algCl : ∀ z : ℂ, IsAlgebraic ↥Ω_sub z → z ∈ Ω_sub := algCl_relAlgClosed _
  have hB₀_le : B₀ ≤ Ω_sub := by
    intro z hz
    rw [mem_algCl_iff]
    exact (isAlgebraic_rat_of_mem_algCl_bot hz).tower_top _
  have hgen_mem : ∀ s, gen s ∈ Ω_sub := fun s =>
    le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨s, rfl⟩)
  have hgen_ne : ∀ s, gen s ≠ 0 := fun s h0 =>
    hgen.transcendental s (by rw [h0]; exact isAlgebraic_zero)
  have hr0_Q : r ≠ 0 := by linarith
  have hr0_C : (r : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hr0_Q
  have hr_B₀ : (r : ℂ) ∈ B₀ := by
    have : (r : ℂ) = algebraMap ℚ ℂ r := by simp
    rw [this]; exact B₀.algebraMap_mem r
  let βC : ℂ := qPow (r : ℂ) r
  have hβ_B₀ : βC ∈ B₀ := qPow_mem_of_relAlgClosed hB₀_rel hr_B₀ hr0_C r
  have hβ_irr : ∀ c : ℚ, (c : ℂ) ≠ βC := qPow_rat_self_irrational hr hnonint
  have hβ_mem : βC ∈ Ω_sub := hB₀_le hβ_B₀
  let y_C : Fin (m + 4) → ℂ := ratSeedY βC gen
  have hy_mem : ∀ j, y_C j ∈ Ω_sub := by
    intro j
    unfold y_C ratSeedY
    split_ifs
    · exact Ω_sub.zero_mem |> fun _ => by
        unfold towerXn; split_ifs; exact hgen_mem _; exact Ω_sub.zero_mem
    · unfold towerXn; split_ifs; exact hgen_mem _; exact Ω_sub.zero_mem
    · refine Ω_sub.mul_mem hβ_mem ?_
      unfold towerXn; split_ifs; exact hgen_mem _; exact Ω_sub.zero_mem
    · refine Ω_sub.mul_mem ?_ ?_
      · unfold towerXn; split_ifs; exact hgen_mem _; exact Ω_sub.zero_mem
      · unfold towerXn; split_ifs; exact hgen_mem _; exact Ω_sub.zero_mem
  have hy_ind : LinearIndependent ℚ y_C := linearIndependent_ratSeedY hgen hβ_B₀ hβ_irr
  let D₀ : Submodule ℚ ℂ := Submodule.span ℚ (Set.range y_C)
  have hD₀_le : ∀ x ∈ D₀, x ∈ Ω_sub := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩; exact hy_mem j
    · exact Ω_sub.zero_mem
    · intro a b _ _ ha hb; exact Ω_sub.add_mem ha hb
    · intro q a _ ha
      rw [Rat.smul_def]
      exact Ω_sub.mul_mem (Ω_sub.algebraMap_mem q) ha
  let bD₀ : Module.Basis (Fin (m + 4)) ℚ D₀ := Module.Basis.span hy_ind
  have hbD₀ : ∀ j, (bD₀ j : ℂ) = y_C j := fun j =>
    congrArg Subtype.val (Module.Basis.span_apply hy_ind j)
  have hN_ne0 : N ≠ 0 := by omega
  have hN_neC : (N : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hN_ne0
  have hN_B₀ : (N : ℂ) ∈ B₀ := by
    have : (N : ℂ) = algebraMap ℚ ℂ (N : ℚ) := by simp
    rw [this]; exact B₀.algebraMap_mem (N : ℚ)
  have hr_mem : (r : ℂ) ∈ Ω_sub := hB₀_le hr_B₀
  have hN_mem : (N : ℂ) ∈ Ω_sub := hB₀_le hN_B₀
  let U : Fin (m + 4) → ℚ → ℂˣ := fun j t =>
    if j.val = 0 then qRootUnit (2 * t) else qPowUnit (ratSeedEv (r : ℂ) (N : ℂ) gen j) t
  have hU_zero : ∀ j, U j 0 = 1 := by
    intro j; apply Units.ext
    simp only [U]; split_ifs <;> simp [qRootUnit, qPowUnit, qRoot_zero, qPow_zero]
  have hU_add : ∀ j t₁ t₂, U j (t₁ + t₂) = U j t₁ * U j t₂ := by
    intro j t₁ t₂; apply Units.ext
    simp only [U]; split_ifs <;> simp [qRootUnit, qPowUnit, qRoot_add, qPow_add, mul_add]
  have hEv_ne : ∀ j : Fin (m + 4), ratSeedEv (r : ℂ) (N : ℂ) gen j ≠ 0 := by
    intro j
    unfold ratSeedEv
    split_ifs with h0 h1 h2
    · exact one_ne_zero
    · exact hr0_C
    · exact hN_neC
    · rw [towerXn_of_lt _ (by omega)]; exact hgen_ne _
  have hEv_mem : ∀ j : Fin (m + 4), ratSeedEv (r : ℂ) (N : ℂ) gen j ∈ Ω_sub := by
    intro j
    unfold ratSeedEv
    split_ifs
    · exact Ω_sub.one_mem
    · exact hr_mem
    · exact hN_mem
    · rw [towerXn_of_lt _ (by omega)]; exact hgen_mem _
  have hqRoot2 : qRoot 2 = 1 := (qRoot_eq_one_iff 2).mpr ⟨1, by norm_num⟩
  have hU_one : ∀ j, ((U j 1 : ℂˣ) : ℂ) = ratSeedEv (r : ℂ) (N : ℂ) gen j := by
    intro j
    simp only [U]
    split_ifs with h0
    · simp [qRootUnit, mul_one, hqRoot2, ratSeedEv, h0]
    · simp [qPowUnit, qPow_one (hEv_ne j)]
  have hU_mem : ∀ j t, ((U j t : ℂˣ) : ℂ) ∈ Ω_sub := by
    intro j t
    simp only [U]
    split_ifs
    · exact qRoot_mem_of_relAlgClosed hΩ_algCl _
    · exact qPow_mem_of_relAlgClosed hΩ_algCl (hEv_mem j) (hEv_ne j) t
  let E₀ : D₀ → ℂˣ := fun d => ∏ j, U j (bD₀.repr d j)
  have hE₀_zero : E₀ 0 = 1 := by simp [E₀, hU_zero]
  have hE₀_add : ∀ a b : D₀, E₀ (a + b) = E₀ a * E₀ b := by
    intro a b
    simp only [E₀, map_add, Finsupp.add_apply, hU_add]
    exact Finset.prod_mul_distrib
  have hE₀_mem : ∀ d : D₀, ((E₀ d : ℂˣ) : ℂ) ∈ Ω_sub := by
    intro d
    simp only [E₀, Units.coe_prod]
    exact prod_mem fun j _ => hU_mem j _
  have hE₀_single : ∀ (j : Fin (m + 4)) (t : ℚ), E₀ (t • bD₀ j) = U j t := by
    intro j t
    simp only [E₀, map_smul, bD₀.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij; simp [Ne.symm hij, hU_zero]
    · simp
  have hE₀_roots : ∀ ζ : ℂˣ, IsOfFinOrder ζ → ∃ d : D₀, E₀ d = ζ := by
    intro ζ hζ
    rcases exists_qRootUnit_of_isOfFinOrder hζ with ⟨q0, hq0⟩
    refine ⟨(q0 / 2) • bD₀ 0, ?_⟩
    rw [hE₀_single, ← hq0]
    apply Units.ext
    simp [U, qRootUnit, show 2 * (q0 / 2) = q0 by ring]
  have hE₀_ry : ∀ h : (r : ℂ) * gen 0 ∈ D₀, ((E₀ ⟨(r : ℂ) * gen 0, h⟩ : ℂˣ) : ℂ) = βC := by
    intro h
    have hd : (⟨(r : ℂ) * gen 0, h⟩ : D₀) = r • bD₀ 1 := by
      apply Subtype.ext
      change (r : ℂ) * gen 0 = r • (bD₀ 1 : ℂ)
      rw [Rat.smul_def, hbD₀ 1]
      simp [y_C, ratSeedY, towerXn]
    rw [hd, hE₀_single]
    simp [U, ratSeedEv, qPowUnit, βC]
  have hE₀_ker : ∀ d : D₀, E₀ d = 1 ↔ ∃ k : ℤ, (d : ℂ) = (k : ℂ) * gen 1 := by
    intro d
    let q : Fin (m + 4) → ℚ := bD₀.repr d
    have hd_sum : (d : ℂ) = ∑ j : Fin (m + 4), (q j : ℂ) * y_C j := by
      have h1 := congrArg (fun x : D₀ => (x : ℂ)) (bD₀.sum_repr d).symm
      rw [Submodule.coe_sum] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      change q j • (bD₀ j : ℂ) = (q j : ℂ) * y_C j
      rw [Rat.smul_def, hbD₀ j]
    constructor
    · intro h1
      have h1C : ((E₀ d : ℂˣ) : ℂ) = 1 := congrArg (fun u : ℂˣ => (u : ℂ)) h1
      let mm : ℕ := ∏ j : Fin (m + 4), (q j).den
      have hm_pos : 0 < mm := Finset.prod_pos fun j _ => (q j).pos
      have hex_int : ∀ j : Fin (m + 4), ∃ a : ℤ, (a : ℚ) = (mm : ℚ) * q j := by
        intro j
        rcases Finset.dvd_prod_of_mem (fun j' => (q j').den) (Finset.mem_univ j) with ⟨c, hc⟩
        refine ⟨(c : ℤ) * (q j).num, ?_⟩
        dsimp only [mm]
        rw [hc]
        have hqj := Rat.mul_den_eq_num (q j)
        push_cast
        linear_combination (c : ℚ) * hqj.symm
      choose a ha using hex_int
      have hroot_m : ((U 0 (q 0) : ℂˣ) : ℂ) ^ mm = 1 := by
        change qRoot (2 * q 0) ^ mm = 1
        dsimp only [qRoot]
        rw [← Complex.exp_nat_mul]
        have harg : (mm : ℂ) * (((2 * q 0 : ℚ) : ℂ) * (Real.pi : ℂ) * Complex.I) =
            (a 0 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          have h0 : (a 0 : ℂ) = (mm : ℂ) * (q 0 : ℂ) := by exact_mod_cast ha 0
          push_cast
          linear_combination (2 * (Real.pi : ℂ) * Complex.I) * h0.symm
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hpow_j : ∀ j : Fin (m + 4), j.val ≠ 0 →
          ((U j (q j) : ℂˣ) : ℂ) ^ mm = (ratSeedEv (r : ℂ) (N : ℂ) gen j) ^ (a j) := by
        intro j hj0
        simp only [U, hj0, ite_false]
        change qPow (ratSeedEv (r : ℂ) (N : ℂ) gen j) (q j) ^ mm =
          (ratSeedEv (r : ℂ) (N : ℂ) gen j) ^ (a j)
        dsimp only [qPow]
        rw [← Complex.exp_nat_mul]
        have hw := hEv_ne j
        have harg : (mm : ℂ) * ((q j : ℂ) * Complex.log (ratSeedEv (r : ℂ) (N : ℂ) gen j)) =
            (a j : ℂ) * Complex.log (ratSeedEv (r : ℂ) (N : ℂ) gen j) := by
          have hj : (a j : ℂ) = (mm : ℂ) * (q j : ℂ) := by exact_mod_cast ha j
          linear_combination Complex.log (ratSeedEv (r : ℂ) (N : ℂ) gen j) * hj.symm
        rw [harg, Complex.exp_int_mul, Complex.exp_log hw]
      have hpow_m : ∏ j : Fin (m + 4),
          (if j.val = 0 then (1 : ℂ) else (ratSeedEv (r : ℂ) (N : ℂ) gen j) ^ (a j)) = 1 := by
        have hpow := congrArg (fun z : ℂ => z ^ mm) h1C
        rw [one_pow] at hpow
        have hE_prod : ((E₀ d : ℂˣ) : ℂ) ^ mm = ∏ j : Fin (m + 4), ((U j (q j) : ℂˣ) : ℂ) ^ mm := by
          dsimp only [E₀, q]
          simp only [Units.coe_prod, Finset.prod_pow]
        rw [hE_prod] at hpow
        refine (Finset.prod_congr rfl fun j _ => ?_).symm.trans hpow
        by_cases hj0 : j.val = 0
        · have hj_eq : j = 0 := Fin.ext hj0
          subst hj_eq
          simp only [Fin.val_zero, ↓reduceIte, hroot_m]
        · simp [hj0, hpow_j j hj0]
      let e : Fin (m + 3) → ℤ := fun s =>
        if hs : 2 ≤ s.val then a ⟨s.val, by omega⟩ else 0
      let c_B₀ : ℂ := (r : ℂ) ^ (a 1) * (N : ℂ) ^ (a (Fin.last (m + 3)))
      have hc_mem : c_B₀ ∈ B₀ := B₀.mul_mem (zpow_mem hr_B₀ _) (zpow_mem hN_B₀ _)
      have hc_ne : c_B₀ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hr0_C) (zpow_ne_zero _ hN_neC)
      have hprod_eq : c_B₀ * (∏ s : Fin (m + 3), gen s ^ (e s)) = 1 := by
        have hgen_prod :
            ∏ s : Fin (m + 3), gen s ^ (e s) =
              ∏ u : Fin (m + 1), gen u.succ.succ ^ (a u.succ.succ.castSucc) := by
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
          simp only [e, Fin.val_zero, Fin.val_succ]
          have h0_e : ¬ (2 : ℕ) ≤ 0 := by decide
          have h1_e : ¬ (2 : ℕ) ≤ 1 := by decide
          simp only [h0_e, ↓reduceDIte, zpow_zero, one_mul, h1_e]
          refine Finset.prod_congr rfl fun u _ => ?_
          have hu2 : 2 ≤ u.val + 2 := by omega
          simp only [hu2, ↓reduceDIte]
          rfl
        have hLHS_prod :
            ∏ j : Fin (m + 4),
              (if j.val = 0 then (1 : ℂ) else (ratSeedEv (r : ℂ) (N : ℂ) gen j) ^ (a j)) =
              c_B₀ * (∏ u : Fin (m + 1), gen u.succ.succ ^ (a u.succ.succ.castSucc)) := by
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
          have hsucc0 : (Fin.succ (0 : Fin (m + 3)) : Fin (m + 4)) = 1 :=
            Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
          rw [hsucc0]
          have h0_term :
              (if (0 : Fin (m + 4)).val = 0 then (1 : ℂ)
                else (ratSeedEv (r : ℂ) (N : ℂ) gen 0) ^ (a 0)) = 1 := by simp
          have h1_term :
              (if (1 : Fin (m + 4)).val = 0 then (1 : ℂ)
                else (ratSeedEv (r : ℂ) (N : ℂ) gen 1) ^ (a 1)) = (r : ℂ) ^ (a 1) := by
            simp [ratSeedEv]
          have hlast_term :
              (if (Fin.last (m + 1)).succ.succ.val = 0 then (1 : ℂ)
                else (ratSeedEv (r : ℂ) (N : ℂ) gen (Fin.last (m + 1)).succ.succ) ^
                  (a (Fin.last (m + 1)).succ.succ)) =
                (N : ℂ) ^ (a (Fin.last (m + 3))) := by
            simp [ratSeedEv, Fin.last]
          have hmid_term :
              ∏ u : Fin (m + 1),
                (if u.castSucc.succ.succ.val = 0 then (1 : ℂ)
                  else (ratSeedEv (r : ℂ) (N : ℂ) gen u.castSucc.succ.succ) ^
                    (a u.castSucc.succ.succ)) =
                ∏ u : Fin (m + 1), gen u.succ.succ ^ (a u.succ.succ.castSucc) := by
            refine Finset.prod_congr rfl fun u _ => ?_
            have hu2 : u.castSucc.succ.succ.val = u.val + 2 := rfl
            have hne0 : u.castSucc.succ.succ.val ≠ 0 := by omega
            have hev_eq : ratSeedEv (r : ℂ) (N : ℂ) gen u.castSucc.succ.succ = gen u.succ.succ := by
              have hult' : u.castSucc.succ.succ.val < m + 3 := by
                have := u.isLt; simp; omega
              unfold ratSeedEv
              split_ifs
              · omega
              · omega
              · have := u.isLt; simp at *; omega
              · rw [towerXn_of_lt gen hult']
                exact congrArg gen (Fin.ext (by simp))
            have ha_eq : u.castSucc.succ.succ = u.succ.succ.castSucc := by ext; simp
            split_ifs with h0c
            · exact absurd h0c hne0
            · rw [hev_eq, ha_eq]
          rw [h0_term, h1_term, hlast_term, hmid_term]
          dsimp only [c_B₀]
          ring
        rw [hgen_prod, ← hLHS_prod]
        exact hpow_m
      obtain ⟨he0, hc1⟩ := zpow_eq_zero_of_algIndep hgen hc_mem hc_ne hprod_eq
      obtain ⟨ha1, ha_last⟩ := zpow_mul_zpow_eq_one hr hnonint hN hc1
      have ha_zero : ∀ j : Fin (m + 4), j ≠ 0 → a j = 0 := by
        intro j hj0
        have hjv0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        by_cases hj1 : j = 1
        · exact hj1 ▸ ha1
        · by_cases hjtop : j = Fin.last (m + 3)
          · exact hjtop ▸ ha_last
          · have hjv1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
            have hjlt : j.val < m + 3 := by
              have := j.isLt
              have hne : j.val ≠ m + 3 := fun h => hjtop (Fin.ext h)
              omega
            have h2le : 2 ≤ j.val := by omega
            have hes := he0 ⟨j.val, hjlt⟩
            simp only [e, h2le, ↓reduceDIte] at hes
            exact hes
      have hq_zero : ∀ j : Fin (m + 4), j ≠ 0 → q j = 0 := by
        intro j hj0
        have hmq := ha j
        rw [ha_zero j hj0, Int.cast_zero] at hmq
        exact (mul_eq_zero.mp hmq.symm).resolve_left (Nat.cast_ne_zero.mpr hm_pos.ne')
      have hroot1 : qRoot (2 * q 0) = 1 := by
        have hE_eq : ((E₀ d : ℂˣ) : ℂ) =
            qRoot (2 * q 0) *
              ∏ j ∈ Finset.univ.erase (0 : Fin (m + 4)), ((U j (q j) : ℂˣ) : ℂ) := by
          simp only [E₀, Units.coe_prod]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 4)))]
          rfl
        have htail1 :
            ∏ j ∈ Finset.univ.erase (0 : Fin (m + 4)), ((U j (q j) : ℂˣ) : ℂ) = 1 := by
          refine Finset.prod_eq_one fun j hj => ?_
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          rw [hq_zero j hj0, hU_zero j, Units.val_one]
        rw [hE_eq, htail1, mul_one] at h1C
        exact h1C
      rcases (qRoot_eq_one_iff (2 * q 0)).mp hroot1 with ⟨k, hk⟩
      have hq0 : q 0 = k := by linarith
      refine ⟨k, ?_⟩
      rw [hd_sum, Fin.sum_univ_succ]
      have htail0 : ∑ j : Fin (m + 3), (q j.succ : ℂ) * y_C j.succ = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hq_zero j.succ (Fin.succ_ne_zero j)]; simp
      rw [htail0, add_zero, hq0]
      simp [y_C, ratSeedY, towerXn]
    · rintro ⟨k, hk⟩
      have hd_eq : d = (k : ℚ) • bD₀ 0 := by
        apply Subtype.ext
        rw [hk]
        change (k : ℂ) * gen 1 = (k : ℚ) • (bD₀ 0 : ℂ)
        rw [Rat.smul_def, hbD₀ 0]
        simp [y_C, ratSeedY, towerXn]
      rw [hd_eq, hE₀_single]
      apply Units.ext
      exact (qRoot_eq_one_iff (2 * (k : ℚ))).mpr ⟨k, rfl⟩
  let P₀ : PartialExpSubfield :=
    { F := Ω_sub
      hF_count := hΩ_count
      hF_algCl := hΩ_algCl
      D := D₀
      hD_le := hD₀_le
      E := E₀
      hE_zero := hE₀_zero
      hE_add := hE₀_add
      hE_mem := hE₀_mem
      hE_roots := hE₀_roots }
  have hy : ∀ j, ratSeedY βC gen j ∈ P₀.D := fun j => Submodule.subset_span ⟨j, rfl⟩
  refine ⟨gen, βC, P₀, hy, hgen, rfl, rfl, hβ_B₀, hβ_irr, hy_ind, rfl, ?_, hE₀_ry, hE₀_ker⟩
  intro j
  have hbj : (⟨ratSeedY βC gen j, hy j⟩ : D₀) = (1 : ℚ) • bD₀ j := by
    rw [one_smul]
    exact (Module.Basis.span_apply hy_ind j).symm
  change ((E₀ ⟨ratSeedY βC gen j, hy j⟩ : ℂˣ) : ℂ) = _
  rw [hbj, hE₀_single, hU_one]

/-- **Proper-subspace predimension on the rational-tower seed:**
Every `W ≤ P₀.D` not containing `T_C = span_ℚ {y_1, ..., y_{m+3}}` satisfies
`dim_ℚ W ≤ trdeg_ℚ ℚ(W ∪ E W)`. -/
private theorem rat_tower_predim_avoiding_seed (m : ℕ) (r : ℚ) (hr : 1 < r)
    (N : ℤ) (hN : 2 ≤ N) (gen : Fin (m + 3) → ℂ) (βC : ℂ) (P₀ : PartialExpSubfield)
    (hy : ∀ j, ratSeedY βC gen j ∈ P₀.D)
    (hgen : AlgebraicIndependent ↥(algCl (⊥ : IntermediateField ℚ ℂ)) gen)
    (hβ_B₀ : βC ∈ algCl (⊥ : IntermediateField ℚ ℂ))
    (hβ_irr : ∀ c : ℚ, (c : ℂ) ≠ βC)
    (hy_ind : LinearIndependent ℚ (ratSeedY βC gen))
    (hD : P₀.D = Submodule.span ℚ (Set.range (ratSeedY βC gen)))
    (hE : ∀ j, ((P₀.E ⟨_, hy j⟩ : ℂˣ) : ℂ) = ratSeedEv (r : ℂ) (N : ℂ) gen j) :
    ∀ (W : Submodule ℚ ℂ) (hW : W ≤ P₀.D),
      ¬ Submodule.span ℚ (Set.range fun j : Fin (m + 3) => ratSeedY βC gen j.succ) ≤ W →
      (Module.finrank ℚ W : Cardinal) ≤
        Algebra.trdeg ℚ ↥(IntermediateField.adjoin ℚ (expGraphSetC P₀ W hW)) := by
  classical
  intro W hW hnot_T
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  rw [← trdeg_adjoin_of_isAlgebraic_base B₀]
  let bD : Module.Basis (Fin (m + 4)) ℚ P₀.D :=
    (Module.Basis.span hy_ind).map (LinearEquiv.ofEq _ _ hD.symm)
  have hbD : ∀ j, (bD j : ℂ) = ratSeedY βC gen j := fun j => by
    simp [bD, Module.Basis.span_apply]
  have hbD' : ∀ j, bD j = ⟨_, hy j⟩ := fun j => Subtype.ext (hbD j)
  have hD_fin : Module.finrank ℚ P₀.D = m + 4 := by
    rw [Module.finrank_eq_card_basis bD, Fintype.card_fin]
  have : FiniteDimensional ℚ P₀.D := Module.Finite.of_basis bD
  have : FiniteDimensional ℚ W := Submodule.finiteDimensional_of_le hW
  let T_C : Submodule ℚ ℂ :=
    Submodule.span ℚ (Set.range fun j : Fin (m + 3) => ratSeedY βC gen j.succ)
  obtain ⟨j₀, hj₀_ne, hj₀W⟩ : ∃ j₀ : Fin (m + 4), j₀ ≠ 0 ∧ ratSeedY βC gen j₀ ∉ W := by
    by_contra hcon
    push Not at hcon
    apply hnot_T
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hcon i.succ (Fin.succ_ne_zero i)
  have hk : Module.finrank ℚ W < m + 4 := by
    by_contra hk4
    have hle : Module.finrank ℚ W ≤ Module.finrank ℚ P₀.D := Submodule.finrank_mono hW
    have hWD : W = P₀.D := Submodule.eq_of_le_of_finrank_eq hW (by omega)
    exact hj₀W (hWD ▸ hy j₀)
  let k : ℕ := Module.finrank ℚ W
  let vB : Module.Basis (Fin k) ℚ W := Module.finBasis ℚ W
  let incl : W →ₗ[ℚ] P₀.D := Submodule.inclusion hW
  let f : W →ₗ[ℚ] (Fin (m + 4) → ℚ) :=
    (Finsupp.linearEquivFunOnFinite ℚ ℚ (Fin (m + 4))).toLinearMap ∘ₗ
      bD.repr.toLinearMap ∘ₗ incl
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Submodule.inclusion_injective hW
    apply bD.repr.injective
    exact (Finsupp.linearEquivFunOnFinite ℚ ℚ (Fin (m + 4))).injective hxy
  let q : Fin k → Fin (m + 4) → ℚ := fun s => f (vB s)
  have hq_ind : LinearIndependent ℚ q :=
    vB.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf_inj)
  have hv_repr : ∀ s, incl (vB s) = ∑ j, q s j • bD j := fun s => (bD.sum_repr _).symm
  have hv_sum : ∀ s, ((vB s : W) : ℂ) = ∑ j, (q s j : ℂ) * ratSeedY βC gen j := by
    intro s
    have h1 := congrArg (fun x : P₀.D => (x : ℂ)) (hv_repr s)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
    change ((vB s : W) : ℂ) = _ at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Rat.smul_def, hbD j]
  have hT' : k = m + 3 → ∃ s, q s 0 ≠ 0 := by
    intro hk3
    by_contra hall
    push Not at hall
    have hWT : W ≤ T_C := by
      intro w hw
      have hw_sum : (⟨w, hw⟩ : W) = ∑ s, vB.repr ⟨w, hw⟩ s • vB s := (vB.sum_repr _).symm
      have hwC : w = ∑ s, vB.repr ⟨w, hw⟩ s • ((vB s : W) : ℂ) := by
        have h1 := congrArg (fun u : W => (u : ℂ)) hw_sum
        rw [Submodule.coe_sum] at h1
        exact h1
      rw [hwC]
      refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
      rw [hv_sum s, Fin.sum_univ_succ, hall s, Rat.cast_zero, zero_mul, zero_add]
      refine Submodule.sum_mem _ fun j _ => ?_
      have hsmul : (q s j.succ : ℂ) * ratSeedY βC gen j.succ =
          q s j.succ • ratSeedY βC gen j.succ := (Rat.smul_def _ _).symm
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have : FiniteDimensional ℚ T_C := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
    have hT_fin : Module.finrank ℚ T_C = m + 3 := by
      have hli : LinearIndependent ℚ (fun i : Fin (m + 3) => ratSeedY βC gen i.succ) :=
        hy_ind.comp _ (Fin.succ_injective _)
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hWT_eq : W = T_C := Submodule.eq_of_le_of_finrank_eq hWT (by rw [hT_fin]; exact hk3)
    apply hj₀W
    rw [hWT_eq]
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj₀_ne
    exact Submodule.subset_span ⟨i, rfl⟩
  let mm : ℕ := ∏ s : Fin k, ∏ j : Fin (m + 4), (q s j).den
  have hm_pos : 0 < mm :=
    Finset.prod_pos fun s _ => Finset.prod_pos fun j _ => (q s j).pos
  have hex_a : ∀ s j, ∃ z : ℤ, (z : ℚ) = (mm : ℚ) * q s j := by
    intro s j
    rcases dvd_trans (Finset.dvd_prod_of_mem (fun j' => (q s j').den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun s' => ∏ j' : Fin (m + 4), (q s' j').den)
          (Finset.mem_univ s)) with ⟨c, hc⟩
    refine ⟨(c : ℤ) * (q s j).num, ?_⟩
    dsimp only [mm]
    rw [hc]
    have hqj := Rat.mul_den_eq_num (q s j)
    push_cast
    linear_combination (c : ℚ) * hqj.symm
  choose a ha using hex_a
  let βB : ↥B₀ := ⟨βC, hβ_B₀⟩
  have hβB : ∀ c : ℚ, (c : ↥B₀) ≠ βB := fun c h => hβ_irr c (congrArg Subtype.val h)
  let φ : FracN (m + 3) ↥B₀ →ₐ[↥B₀] ℂ :=
    IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.mp hgen)
  have hφ_X : ∀ u, φ (ratSeedXF (↥B₀) m u) = gen u := by
    intro u
    dsimp only [φ, ratSeedXF, towerXF]
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    exact MvPolynomial.aeval_X gen u
  have hφ_X' : (fun u => φ (ratSeedXF (↥B₀) m u)) = gen := funext hφ_X
  have hφ_β : φ (algebraMap (↥B₀) (FracN (m + 3) ↥B₀) βB) = βC := by
    rw [AlgHom.commutes]; rfl
  let L_W : IntermediateField ↥B₀ ℂ := IntermediateField.adjoin ↥B₀ (expGraphSetC P₀ W hW)
  refine ratSeed_trdeg_of_lift φ hβB (r := r) (hr := by linarith) (N := N) (hN := by omega)
    hk q hq_ind hT' mm hm_pos a ha L_W ?_ ?_
  · intro s
    have hEq : φ (ratSeedF βB a s) = (mm : ℂ) * ((vB s : W) : ℂ) := by
      simp only [ratSeedF, map_sum, map_mul, map_intCast]
      simp only [ratSeedY_map, hφ_β, hφ_X']
      rw [hv_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have haC : (a s j : ℂ) = (mm : ℂ) * (q s j : ℂ) := by exact_mod_cast ha s j
      rw [haC]; ring
    rw [hEq]
    exact L_W.mul_mem (L_W.natCast_mem mm)
      (IntermediateField.subset_adjoin ↥B₀ _ (Or.inl (vB s).2))
  · intro s
    have hEv : ∀ j, ((P₀.E (bD j) : ℂˣ) : ℂ) = ratSeedEv (r : ℂ) (N : ℂ) gen j := by
      intro j; rw [hbD']; exact hE j
    have hmd : mm • incl (vB s) = ∑ j, a s j • bD j := by
      rw [hv_repr, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Int.cast_smul_eq_zsmul ℚ (a s j), ha s j, ← Nat.cast_smul_eq_nsmul ℚ mm, smul_smul]
    have hunit : P₀.E (incl (vB s)) ^ mm = ∏ j, P₀.E (bD j) ^ (a s j) := by
      rw [← P₀.map_nsmul, hmd, PartialExpSubfield.map_sum']
      exact Finset.prod_congr rfl fun j _ => P₀.map_zsmul (bD j) (a s j)
    have hEq : φ (ratSeedG r N a s) = ((P₀.E (incl (vB s)) : ℂˣ) : ℂ) ^ mm := by
      simp only [ratSeedG, map_prod, map_zpow₀, ratSeedEv_map, map_ratCast, map_intCast, hφ_X']
      have h1 := congrArg (fun u : ℂˣ => (u : ℂ)) hunit
      simp only [Units.val_pow_eq_pow_val, Units.coe_prod, Units.val_zpow_eq_zpow_val, hEv] at h1
      exact h1.symm
    rw [hEq]
    exact L_W.pow_mem (IntermediateField.subset_adjoin ↥B₀ _ (Or.inr ⟨vB s, rfl⟩)) mm

/-- Transfers proper-subspace predimension avoiding `T_C` through the free ELA-closure `elaField P₀`. -/
private theorem ela_rat_tower_predim_avoiding (P₀ : PartialExpSubfield) (T_C : Submodule ℚ ℂ)
    (_hT_le : T_C ≤ P₀.D)
    (hprop : ∀ (W : Submodule ℚ ℂ) (hW : W ≤ P₀.D), ¬ T_C ≤ W →
      (Module.finrank ℚ W : Cardinal) ≤
        Algebra.trdeg ℚ ↥(IntermediateField.adjoin ℚ (expGraphSetC P₀ W hW)))
    (V : Submodule ℚ ↥(elaField P₀)) (hV_fd : FiniteDimensional ℚ V)
    (hnot_T : ¬ T_C.comap (Submodule.subtype (elaField P₀).toSubmodule) ≤ V) :
    ExponentialFieldBarrier.ZilberPredimNonnegOverQBar (D := ⊤) (fun x => elaExp P₀ x.1) V
      le_top := by
  classical
  let K_sub := elaField P₀
  let K := ↥K_sub
  unfold ExponentialFieldBarrier.ZilberPredimNonnegOverQBar
  rw [trdeg_adjoin_algCl_eq, ← Module.finrank_eq_rank ℚ V]
  let emb : K →ₗ[ℚ] ℂ := Submodule.subtype K_sub.toSubmodule
  have hemb_inj : Function.Injective emb := Subtype.val_injective
  let V_C : Submodule ℚ ℂ := V.map emb
  have hVC_eq : V_C = LinearMap.range (emb.domRestrict V) :=
    (LinearMap.range_domRestrict V emb).symm
  have hV_fin_eq : Module.finrank ℚ V_C = Module.finrank ℚ V := by
    rw [hVC_eq]
    exact (LinearEquiv.ofInjective (emb.domRestrict V)
      (fun a b h => Subtype.ext (hemb_inj h))).finrank_eq.symm
  have hV_C_fd : FiniteDimensional ℚ V_C := by
    rw [hVC_eq]
    exact (LinearEquiv.ofInjective (emb.domRestrict V)
      (fun a b h => Subtype.ext (hemb_inj h))).finiteDimensional
  let bV := Module.finBasis ℚ V_C
  have hex_stage : ∀ i : Fin (Module.finrank ℚ V_C),
      ∃ n : ℕ, (bV i : ℂ) ∈ (elaChain P₀ n).D := by
    intro i
    rcases (bV i).2 with ⟨u, _, hu_eq⟩
    obtain ⟨s, hs⟩ := (mem_elaField_iff P₀ u.1).mp u.2
    obtain ⟨n, hn⟩ := elaChain_mem_D_eventually P₀ s hs
    exact ⟨n, hu_eq ▸ hn⟩
  choose n_of hn_of using hex_stage
  let M : ℕ := Finset.univ.sup n_of
  have hVM : V_C ≤ (elaChain P₀ M).D := by
    intro w hw
    have hw_sum : (⟨w, hw⟩ : V_C) = ∑ i, bV.repr ⟨w, hw⟩ i • bV i := (bV.sum_repr _).symm
    have hwC : w = ∑ i, bV.repr ⟨w, hw⟩ i • (bV i : ℂ) := by
      have h1 := congrArg (fun u : V_C => (u : ℂ)) hw_sum
      rw [Submodule.coe_sum] at h1
      exact h1
    rw [hwC]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact (elaChain_extends P₀ (Finset.le_sup (f := n_of) (Finset.mem_univ i))).hD (hn_of i)
  have hS3 := S3_relative_predim_chain (elaChain P₀) (elaChain_isFreeStep P₀) M V_C hV_C_fd hVM
  let W_C : Submodule ℚ ℂ := V_C ⊓ P₀.D
  have hW_not_T : ¬ T_C ≤ W_C := by
    intro hle
    apply hnot_T
    intro u huT
    have huW : (u : ℂ) ∈ W_C := hle huT
    rcases huW.1 with ⟨v, hvV, hvu⟩
    exact (Subtype.ext hvu) ▸ hvV
  have hW_C_fd : FiniteDimensional ℚ W_C := Submodule.finiteDimensional_of_le inf_le_left
  let L₀_C : IntermediateField ℚ ℂ :=
    IntermediateField.adjoin ℚ (expGraphSetC P₀ W_C inf_le_right)
  have hW_C_le_trL0 : (Module.finrank ℚ W_C : Cardinal) ≤ Algebra.trdeg ℚ ↥L₀_C :=
    hprop W_C inf_le_right hW_not_T
  have hL0_le_P0 : L₀_C ≤ P₀.F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro w (hw | ⟨x, rfl⟩)
    · exact P₀.hD_le w hw.2
    · exact P₀.hE_mem ⟨x.1, x.2.2⟩
  let S_V_C : Set ℂ := expGraphSetC (elaChain P₀ M) V_C hVM
  have hL0_le_LV : L₀_C ≤ IntermediateField.adjoin ℚ S_V_C := by
    rw [IntermediateField.adjoin_le_iff]
    rintro w (hw | ⟨x, rfl⟩)
    · exact IntermediateField.subset_adjoin ℚ S_V_C (Or.inl hw.1)
    · refine IntermediateField.subset_adjoin ℚ S_V_C (Or.inr ⟨⟨x.1, x.2.1⟩, ?_⟩)
      exact congrArg (fun u : ℂˣ => (u : ℂ))
        ((elaChain_extends P₀ (Nat.zero_le M)).hE x.1 x.2.2)
  have hadd_base := trdeg_add_base_le hL0_le_P0 S_V_C hL0_le_LV
  let L_V_C : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S_V_C
  let L_V_K : IntermediateField ℚ K :=
    IntermediateField.adjoin ℚ
      (ExponentialFieldBarrier.expGraphSet (D := ⊤) (fun x => elaExp P₀ x.1) V le_top)
  have htr_LV : Algebra.trdeg ℚ ↥L_V_C ≤ Algebra.trdeg ℚ ↥L_V_K := by
    have hsub : L_V_C ≤ L_V_K.map K_sub.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (⟨v, hvV, rfl⟩ | ⟨⟨w', ⟨v, hvV, hvw⟩⟩, rfl⟩)
      · exact ⟨v, IntermediateField.subset_adjoin ℚ _ (Or.inl hvV), rfl⟩
      · refine ⟨((elaExp P₀ v : Kˣ) : K),
          IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨⟨v, hvV⟩, rfl⟩), ?_⟩
        change ((elaExpC P₀ v : ℂˣ) : ℂ) = _
        have hvM : v.1 ∈ (elaChain P₀ M).D := hVM ⟨v, hvV, rfl⟩
        rw [elaExpC_eq_stage P₀ v M hvM]
        congr 2
        exact Subtype.ext hvw
    let ψ : ↥L_V_C →ₐ[ℚ] ↥L_V_K :=
      (L_V_K.equivMap K_sub.val).symm.toAlgHom.comp (IntermediateField.inclusion hsub)
    exact trdeg_le_of_injective ψ
      ((L_V_K.equivMap K_sub.val).symm.injective.comp (IntermediateField.inclusion_injective hsub))
  calc (Module.finrank ℚ V : Cardinal)
      = (Module.finrank ℚ V_C : Cardinal) := by rw [hV_fin_eq]
    _ ≤ Algebra.trdeg ↥(elaChain P₀ 0).F (IntermediateField.adjoin ↥(elaChain P₀ 0).F S_V_C) +
          (Module.finrank ℚ W_C : Cardinal) := hS3
    _ ≤ Algebra.trdeg ↥(elaChain P₀ 0).F (IntermediateField.adjoin ↥(elaChain P₀ 0).F S_V_C) +
          Algebra.trdeg ℚ ↥L₀_C := by gcongr
    _ = Algebra.trdeg ℚ ↥L₀_C +
          Algebra.trdeg ↥P₀.F (IntermediateField.adjoin ↥P₀.F S_V_C) := add_comm _ _
    _ ≤ Algebra.trdeg ℚ ↥L_V_C := hadd_base
    _ ≤ Algebra.trdeg ℚ ↥L_V_K := htr_LV

/-- **Universal `^h r = N` Cyclic-Kernel Lock-1 Barrier (`∀ h ≥ 4`, `r ∈ ℚ_{>1} \ ℤ`, `N ≥ 2`):**
Constructs a countable algebraically closed characteristic-0 exponential field `(K, E)` with
surjective `E`, cyclic kernel `τ ℤ` (`Transcendental ℚ τ`), realizing `^h_ℓ r = N`
(`IsRationalTower E r ℓ_K h hh t`, `t ⟨h - 1, _⟩ = N`) with `ℚ`-LI `(h - 1)`-tuple
`ratTowerTuple ℓ_K t`, satisfying `ExpFieldSchanuelLe K E (h - 2)`,
`SatisfiesSchanuelPredimUpTo K E (h - 2)`, `SatisfiesSchanuelDefect K E 1`, `Strong4EFull`, `4E`,
`5E`, `6E`, `AIL`, `GS`, `Baker`, `HL`, and `LW`, while having `trdeg = h - 2` (`defect = -1`) and
violating `ExpFieldSchanuelAt` and `ExpFieldSchanuelLe K E (h - 1)`. -/
theorem universal_rational_tower_cyclic_barrier (h : ℕ) (hh : 4 ≤ h)
    (r : ℚ) (hr : 1 < r) (hnonint : ¬ ∃ z : ℤ, r = (z : ℚ)) (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ ℓ_K : K) (t : Fin h → K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      Transcendental ℚ τ ∧ (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      IsRationalTower E r ℓ_K h hh t ∧ t ⟨h - 1, by omega⟩ = (N : K) ∧
      LinearIndependent ℚ (ratTowerTuple ℓ_K t) ∧
      ExpFieldSchanuelLe K E (h - 2) ∧ SatisfiesSchanuelPredimUpTo K E (h - 2) ∧
      Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            (Set.range (ratTowerTuple ℓ_K t) ∪
              Set.range (fun k => ((E (ratTowerTuple ℓ_K t k) : Kˣ) : K)))) =
        ((h - 2 : ℕ) : Cardinal) ∧
      ¬ ExpFieldSchanuelAt K E (ratTowerTuple ℓ_K t) ∧
      ¬ ExpFieldSchanuelLe K E (h - 1) ∧
      SatisfiesSchanuelDefect K E 1 ∧ SatisfiesSchanuelDefectSubspace K E 1 ∧
      ¬ SatisfiesSchanuelDefect K E 0 ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesStrongFourExp K E ∧
      SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
      SatisfiesAIL K E ∧ SatisfiesGelfondSchneider K E ∧
      SatisfiesBaker K E ∧ SatisfiesHermiteLindemann K E ∧
      SatisfiesLWOverQBar K E ∧ SatisfiesLW K E := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 4 := ⟨h - 4, by omega⟩
  obtain ⟨gen, βC, P₀, hy, hgen, hF, hβ_eq, hβ_B₀, hβ_irr, hy_ind, hD, hE, hE_ry, hkerC⟩ :=
    exists_rat_tower_seed_cyclic m r hr hnonint N hN
  let K_sub : IntermediateField ℚ ℂ := elaField P₀
  let K := ↥K_sub
  have : IsAlgClosed K := isAlgClosed_elaField P₀
  have : Countable K := countable_elaField P₀
  let E : K → Kˣ := elaExp P₀
  have h0 : E 0 = 1 := elaExp_zero P₀
  have hadd : ∀ a b : K, E (a + b) = E a * E b := elaExp_add P₀
  have hsurj : Function.Surjective E := elaExp_surjective P₀
  have hF_le : P₀.F ≤ K_sub := elaChain_F_le_elaField P₀ 0
  have hgenF : ∀ s, gen s ∈ P₀.F := by
    rw [hF]
    exact fun s => le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨s, rfl⟩)
  have hB₀_le_F : algCl (⊥ : IntermediateField ℚ ℂ) ≤ P₀.F := by
    intro z hz
    rw [hF, mem_algCl_iff]
    exact (isAlgebraic_rat_of_mem_algCl_bot hz).tower_top _
  let g : Fin (m + 3) → K := fun s => ⟨gen s, hF_le (hgenF s)⟩
  let ℓ_K : K := g 0
  let τ : K := g 1
  let β_K : K := ⟨βC, hF_le (hB₀_le_F hβ_B₀)⟩
  let t : Fin (m + 4) → K := fun j =>
    if hj0 : j.val = 0 then (r : K)
    else if hj1 : j.val = 1 then β_K
    else ratSeedEv (r : K) (N : K) g j
  let f : K →ₗ[ℚ] ℂ := Submodule.subtype K_sub.toSubalgebra.toSubmodule
  have hf_inj : Function.Injective f := Subtype.val_injective
  have hval : ∀ j, ((ratSeedY β_K g j : K) : ℂ) = ratSeedY βC gen j := fun j =>
    ratSeedY_map K_sub.val β_K g j
  have hg_ind : AlgebraicIndependent ℚ g := by
    have hQ : AlgebraicIndependent ℚ gen :=
      hgen.restrictScalars (algebraMap ℚ ↥(algCl (⊥ : IntermediateField ℚ ℂ))).injective
    exact AlgebraicIndependent.of_comp K_sub.val hQ
  have hτ : Transcendental ℚ τ := hg_ind.transcendental 1
  have hker : ∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ := by
    intro z
    rw [elaExp_ker P₀ z]
    constructor
    · rintro ⟨hzD, hEz⟩
      rcases (hkerC ⟨z.1, hzD⟩).mp hEz with ⟨k, hk⟩
      refine ⟨k, Subtype.ext ?_⟩
      change (z : ℂ) = K_sub.val ((k : K) * τ)
      simp only [τ, map_mul, map_intCast]; exact hk
    · rintro ⟨k, hk⟩
      have hkC : (z : ℂ) = (k : ℂ) * gen 1 := by
        have h1 : (z : ℂ) = K_sub.val ((k : K) * τ) := congrArg (fun w : K => (w : ℂ)) hk
        simp only [τ, map_mul, map_intCast] at h1; exact h1
      have hzD : z.1 ∈ P₀.D := by
        have hmem : (k : ℚ) • ratSeedY βC gen 0 ∈ P₀.D := P₀.D.smul_mem _ (hy 0)
        have hEq : (k : ℚ) • ratSeedY βC gen 0 = (z : ℂ) := by
          rw [hkC, Rat.smul_def, ratSeedY, towerXn]
          simp only [Fin.val_zero, ↓reduceIte, show (1 : ℕ) < m + 3 by omega, ↓reduceDIte]
          rfl
        exact hEq ▸ hmem
      exact ⟨hzD, (hkerC ⟨z.1, hzD⟩).mpr ⟨k, hkC⟩⟩
  have hEv : ∀ j, ((E (ratSeedY β_K g j) : Kˣ) : K) = ratSeedEv (r : K) (N : K) g j := by
    intro j
    apply Subtype.ext
    have hx : ((ratSeedY β_K g j : K) : ℂ) ∈ (elaChain P₀ 0).D := by
      rw [hval]; exact hy j
    change ((elaExpC P₀ (ratSeedY β_K g j) : ℂˣ) : ℂ) = _
    rw [elaExpC_eq_stage P₀ _ 0 hx]
    have h1 : ((elaChain P₀ 0).E ⟨_, hx⟩ : ℂˣ) = P₀.E ⟨_, hy j⟩ := by
      congr 1; exact Subtype.ext (hval j)
    rw [h1, hE j]
    have h2 := ratSeedEv_map K_sub.val (r : K) (N : K) g j
    simp only [map_ratCast, map_intCast] at h2
    exact h2.symm
  have hEℓ : ((E ℓ_K : Kˣ) : K) = (r : K) := by
    have h1 := hEv 1
    have hy1 : ratSeedY β_K g 1 = ℓ_K := by simp [ratSeedY, towerXn, ℓ_K]
    rw [hy1] at h1
    simpa [ratSeedEv] using h1
  have ht0 : t ⟨0, by omega⟩ = (r : K) := by simp [t]
  have ht1 : t ⟨1, by omega⟩ = β_K := by simp [t]
  have ht1_alg : IsAlgebraic ℚ (t ⟨1, by omega⟩) := by
    rw [ht1]
    have hr0C : (r : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (by linarith)
    refine ⟨Polynomial.X ^ r.den - Polynomial.C (r ^ r.num), ?_, ?_⟩
    · intro h0'
      have hc := congrArg (fun p : Polynomial ℚ => p.coeff r.den) h0'
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, ↓reduceIte,
        r.pos.ne', Polynomial.coeff_zero, sub_zero] at hc
      exact one_ne_zero hc
    · apply Subtype.ext
      change K_sub.val (Polynomial.aeval β_K (Polynomial.X ^ r.den - Polynomial.C (r ^ r.num))) = 0
      rw [← Polynomial.aeval_algHom_apply]
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change βC ^ r.den - algebraMap ℚ ℂ (r ^ r.num) = 0
      rw [hβ_eq, qPow_pow_den hr0C]
      simp
  have ht1_irr : ¬ ∃ q : ℚ, (q : K) = t ⟨1, by omega⟩ := by
    rw [ht1]
    rintro ⟨q, hq⟩
    apply hβ_irr q
    have h1 := congrArg (fun z : K => (z : ℂ)) hq
    rw [← map_ratCast K_sub.val q]
    exact h1
  have hErℓ : ((E ((r : K) * ℓ_K) : Kˣ) : K) = t ⟨1, by omega⟩ := by
    rw [ht1]
    apply Subtype.ext
    have hmem : (r : ℂ) * gen 0 ∈ P₀.D := by
      have h1 : r • ratSeedY βC gen 1 ∈ P₀.D := P₀.D.smul_mem r (hy 1)
      simpa [ratSeedY, towerXn, Rat.smul_def] using h1
    change ((elaExpC P₀ ((r : K) * ℓ_K) : ℂˣ) : ℂ) = βC
    have hval' : (((r : K) * ℓ_K : K) : ℂ) = (r : ℂ) * gen 0 := by
      change K_sub.val ((r : K) * ℓ_K) = _; rw [map_mul, map_ratCast]; rfl
    have hmem' : (((r : K) * ℓ_K : K) : ℂ) ∈ (elaChain P₀ 0).D := by rw [hval']; exact hmem
    rw [elaExpC_eq_stage P₀ _ 0 hmem']
    have h2 := hE_ry hmem
    have hsub : (⟨(((r : K) * ℓ_K : K) : ℂ), hmem'⟩ : P₀.D) = ⟨(r : ℂ) * gen 0, hmem⟩ :=
      Subtype.ext hval'
    exact (congrArg (fun d : P₀.D => ((P₀.E d : ℂˣ) : ℂ)) hsub).trans h2
  have ht_ge2 : ∀ (j : ℕ) (hj2 : 2 ≤ j) (hj_top : j < m + 3),
      t ⟨j, by omega⟩ = g ⟨j, hj_top⟩ := by
    intro j hj2 hj_top
    have hj0 : j ≠ 0 := by omega
    have hj1 : j ≠ 1 := by omega
    have hj_last : j ≠ m + 3 := by omega
    simp [t, hj0, hj1, ratSeedEv, hj_last, towerXn, hj_top]
  have htop : t ⟨m + 4 - 1, by omega⟩ = (N : K) := by
    simp [t, ratSeedEv]
  have ht_step : ∀ (j : ℕ), 1 ≤ j → ∀ (hj : j + 1 < m + 4),
      ((E (t ⟨j, by omega⟩ * ℓ_K) : Kˣ) : K) = t ⟨j + 1, hj⟩ := by
    intro j hj1 hj
    by_cases hjeq1 : j = 1
    · subst hjeq1
      have hEv2 := hEv ⟨2, by omega⟩
      have h2lt : 2 < m + 3 := by omega
      have hy2 : ratSeedY β_K g ⟨2, by omega⟩ = β_K * ℓ_K := by simp [ratSeedY, towerXn, ℓ_K]
      rw [ht1, ← hy2, hEv2]
      rw [ht_ge2 2 le_rfl h2lt]
      simp [ratSeedEv, towerXn, h2lt]
    · have hj2 : 2 ≤ j := by omega
      have hj_lt : j < m + 3 := by omega
      rw [ht_ge2 j hj2 hj_lt]
      have hyj : ratSeedY β_K g ⟨j + 1, hj⟩ = g ⟨j, hj_lt⟩ * ℓ_K := by
        have hne0 : j ≠ 0 := by omega
        have hj1_2 : j + 1 ≠ 2 := by omega
        simp [ratSeedY, hj1_2, hne0, towerXn, hj_lt, ℓ_K]
      rw [← hyj, hEv ⟨j + 1, hj⟩]
      by_cases htop' : j + 1 = m + 3
      · have hidx : (⟨j + 1, hj⟩ : Fin (m + 4)) = ⟨m + 4 - 1, by omega⟩ := Fin.ext htop'
        rw [hidx, htop]
        simp [ratSeedEv]
      · have hlt' : j + 1 < m + 3 := by omega
        rw [ht_ge2 (j + 1) (by omega) hlt']
        have hne0 : j ≠ 0 := by omega
        have hne_m2 : j ≠ m + 2 := by omega
        simp [ratSeedEv, towerXn, hlt', hne0, hne_m2]
  let htow : IsRationalTower E r ℓ_K (m + 4) (by omega) t :=
    { hEℓ := hEℓ
      ht_zero := ht0
      ht_one_E := hErℓ
      ht_one_alg := ht1_alg
      ht_one_irr := ht1_irr
      ht_step := ht_step }
  have hu_eq : ratTowerTuple ℓ_K t = fun j : Fin (m + 3) => ratSeedY β_K g j.succ := by
    funext ⟨k, hk⟩
    dsimp only [ratTowerTuple]
    split_ifs with hk0
    · subst hk0
      simp [ratSeedY, towerXn, ℓ_K]
    · by_cases hk1 : k = 1
      · subst hk1
        rw [ht1]
        simp [ratSeedY, Fin.succ, towerXn, ℓ_K]
      · have hk2 : 2 ≤ k := by omega
        have hk_lt : k < m + 3 := by omega
        rw [ht_ge2 k hk2 hk_lt]
        have hks1 : k ≠ 0 := hk0
        have hks2 : k ≠ 1 := hk1
        simp [ratSeedY, Fin.succ, hks1, hks2, towerXn, hk_lt, ℓ_K]
  have hy_indK : LinearIndependent ℚ (ratSeedY β_K g) :=
    LinearIndependent.of_comp f (by
      have hcomp : f ∘ ratSeedY β_K g = ratSeedY βC gen := funext hval
      rwa [hcomp])
  have hu_li : LinearIndependent ℚ (ratTowerTuple ℓ_K t) := by
    rw [hu_eq]
    exact hy_indK.comp Fin.succ (Fin.succ_injective (m + 3))
  let T_C : Submodule ℚ ℂ :=
    Submodule.span ℚ (Set.range fun j : Fin (m + 3) => ratSeedY βC gen j.succ)
  let T_K : Submodule ℚ K := T_C.comap (Submodule.subtype K_sub.toSubmodule)
  have hT_le_D : T_C ≤ P₀.D := by
    rw [hD, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j.succ, rfl⟩
  have hT_eq : T_K = Submodule.span ℚ (Set.range (ratTowerTuple ℓ_K t)) := by
    have hmap : T_C = (Submodule.span ℚ (Set.range (ratTowerTuple ℓ_K t))).map f := by
      have hfy : f ∘ (fun j : Fin (m + 3) => ratSeedY β_K g j.succ) =
          fun j : Fin (m + 3) => ratSeedY βC gen j.succ := by
        funext j; exact hval j.succ
      rw [hu_eq, Submodule.map_span, ← Set.range_comp, hfy]
    change T_C.comap f = _
    rw [hmap]
    exact Submodule.comap_map_eq_of_injective hf_inj _
  have hpred : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ T_K ≤ V →
      ExponentialFieldBarrier.ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V
        le_top := by
    intro V hV hnot
    exact ela_rat_tower_predim_avoiding P₀ T_C hT_le_D
      (rat_tower_predim_avoiding_seed m r hr N hN gen βC P₀ hy hgen hβ_B₀ hβ_irr hy_ind hD hE)
      V hV hnot
  have hrank : Module.finrank ℚ T_K = m + 3 := by
    rw [hT_eq, finrank_span_eq_card hu_li, Fintype.card_fin]
    omega
  have : FiniteDimensional ℚ T_K := Module.finite_of_finrank_pos (by omega)
  have hUp : SatisfiesSchanuelPredimUpTo K E (m + 2) :=
    satisfiesSchanuelPredimUpTo_of_predim_avoiding_subspace E T_K (by omega) hpred
  have hSle : ExpFieldSchanuelLe K E (m + 2) :=
    expFieldSchanuelLe_of_predimUpTo h0 hadd hUp
  have hT_ne : T_K ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    have h0_mem : ratTowerTuple ℓ_K t ⟨0, by omega⟩ ∈ T_K := by
      rw [hT_eq]
      exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
    exact ⟨ratTowerTuple ℓ_K t ⟨0, by omega⟩, h0_mem, hu_li.ne_zero ⟨0, by omega⟩⟩
  have hS1 : SatisfiesSchanuelDefectSubspace K E 1 :=
    satisfiesSchanuelDefectSubspace_one_of_predim_avoiding E T_K hT_ne hpred
  have hT1 : SatisfiesSchanuelDefect K E 1 :=
    satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd hS1
  have htop_alg : IsAlgebraic ℚ (t ⟨m + 4 - 1, by omega⟩) := by
    rw [htop]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (N : ℚ))
  have htr_le : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range (ratTowerTuple ℓ_K t) ∪
          Set.range (fun k => ((E (ratTowerTuple ℓ_K t k) : Kˣ) : K)))) ≤
      ((m + 2 : ℕ) : Cardinal) :=
    rationalTower_trdeg_le_of_top_isAlgebraic (by omega) htow htop_alg
  obtain ⟨htr_eq, hnotAt, hnotLe⟩ :=
    exact_trdeg_of_defect_one_and_le hT1 hu_li htr_le
  have hT0 : ¬ SatisfiesSchanuelDefect K E 0 := by
    intro h0def
    apply hnotAt
    intro hli
    have h1 := h0def (m + 3) (ratTowerTuple ℓ_K t) hli
    rwa [trdeg_adjoin_algCl_eq, Nat.cast_zero, add_zero] at h1
  have hℓ0 : ℓ_K ≠ 0 := by
    intro h0eq
    rw [h0eq, h0, Units.val_one] at hEℓ
    have hr1 : r = 1 := by exact_mod_cast hEℓ.symm
    linarith
  have hanchor_LW : ∃ d₁ ∈ T_K, Transcendental ℚ d₁ := by
    by_cases hℓ_alg : IsAlgebraic ℚ ℓ_K
    · have hm_mem : ratTowerTuple ℓ_K t ⟨m + 2, by omega⟩ ∈ T_K := by
        rw [hT_eq]
        exact Submodule.subset_span ⟨⟨m + 2, by omega⟩, rfl⟩
      refine ⟨ratTowerTuple ℓ_K t ⟨m + 2, by omega⟩, hm_mem, ?_⟩
      have hmem : ratTowerTuple ℓ_K t ⟨m + 2, by omega⟩ = g ⟨m + 2, by omega⟩ * ℓ_K := by
        dsimp only [ratTowerTuple]
        have hne0 : m + 2 ≠ 0 := by omega
        simp only [hne0, ↓reduceDIte]
        rw [ht_ge2 (m + 2) (by omega) (by omega)]
      rw [hmem, mul_comm]
      exact transcendental_mul_of_isAlgebraic hℓ_alg hℓ0 (hg_ind.transcendental ⟨m + 2, by omega⟩)
    · have h0_mem : ratTowerTuple ℓ_K t ⟨0, by omega⟩ ∈ T_K := by
        rw [hT_eq]
        exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
      exact ⟨ratTowerTuple ℓ_K t ⟨0, by omega⟩, h0_mem, by
        simp only [ratTowerTuple, ↓reduceDIte]
        exact hℓ_alg⟩
  have hLWQ : SatisfiesLWOverQBar K E :=
    satisfiesLWOverQBar_of_predim_avoiding_subspace E h0 hadd T_K hanchor_LW hpred
  have hanchor_AIL : ∃ d₀ ∈ T_K, Transcendental ℚ ((E d₀ : Kˣ) : K) := by
    have h1_mem : ratTowerTuple ℓ_K t ⟨1, by omega⟩ ∈ T_K := by
      rw [hT_eq]
      exact Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩
    refine ⟨ratTowerTuple ℓ_K t ⟨1, by omega⟩, h1_mem, ?_⟩
    have h1 : ratTowerTuple ℓ_K t ⟨1, by omega⟩ = t ⟨1, by omega⟩ * ℓ_K := by
      simp [ratTowerTuple]
    rw [h1, ht_step 1 le_rfl (by omega), ht_ge2 2 le_rfl (by omega)]
    exact hg_ind.transcendental ⟨2, by omega⟩
  have hAIL : SatisfiesAIL K E :=
    satisfiesAIL_of_predim_avoiding_subspace E h0 hadd T_K hanchor_AIL hpred
  obtain ⟨-, hHL, hGS, hBaker, h4, h5, h6⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  have hS4F : SatisfiesStrongFourExpFull K E := strongFourExpFull_of_ail h0 hadd hAIL
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    E, τ, ℓ_K, t,
    h0, hadd, hsurj, hτ, hker, htow, htop, hu_li, hSle, hUp,
    htr_eq, hnotAt, hnotLe, hT1, hS1, hT0,
    hS4F, satisfiesStrongFourExp_of_full hS4F, h4, h5, h6,
    hAIL, hGS, hBaker, hHL, hLWQ, satisfiesLW_of_satisfiesLWOverQBar hLWQ⟩

/-- **Universal `^h r = N` (`r ∈ ℚ_{>1}`, `r ∉ ℤ`) Lock-1 Minimality Theorem (`∀ h ≥ 4`, exact rank `n = h - 1`):**
1. **Positive side (`n = h - 1` suffices):** `ExpFieldSchanuelLe K E (h - 1)` in any char-0
   exponential field with `E 0 = 1` (and `ExpFieldSchanuelAt K E (ratTowerTuple ℓ_K t)` with
   `LinearIndependent ℚ`) forces `t_h` transcendental over `ℚ`, hence `t_h ∉ ℚ` and `t_h ≠ N`.
   On `(ℝ, exp)`, `RealSchanuelProp (h - 1)` implies `Transcendental ℚ (tetration (r : ℝ) h)`.
2. **Barrier side (`n = h - 2` strictly insufficient):** For every non-integer rational `r > 1`
   and `N ≥ 2`, an algebraically closed char-0 exponential field `(K, E)` with cyclic kernel
   `τ ℤ` realizes `^h_ℓ r = N` together with `ExpFieldSchanuelLe K E (h - 2)`, `Strong4EFull`,
   `4E`, `5E`, `6E`, `AIL`, `GS`, `Baker`, `HL`, `LW`, and defect-1 Schanuel, while
   `trdeg = h - 2 < h - 1`, so `ExpFieldSchanuelLe K E (h - 1)` fails. -/
theorem universal_rational_tower_lock1_minimality (h : ℕ) (hh : 4 ≤ h) :
    (∀ (K : Type) [Field K] [CharZero K] (E : K → Kˣ) {r : ℚ} (_hr : 1 < r) (ℓ_K : K)
      (t : Fin h → K),
      E 0 = 1 → IsRationalTower E r ℓ_K h hh t →
      ExpFieldSchanuelLe K E (h - 1) →
      LinearIndependent ℚ (ratTowerTuple ℓ_K t) ∧
        Transcendental ℚ (t ⟨h - 1, by omega⟩) ∧
        (¬ ∃ q : ℚ, t ⟨h - 1, by omega⟩ = (q : K)) ∧
        (∀ N : ℤ, t ⟨h - 1, by omega⟩ ≠ (N : K))) ∧
    (∀ (r : ℚ), 1 < r → (¬ ∃ m : ℤ, r = (m : ℚ)) →
      RealSchanuelProp (h - 1) →
      Transcendental ℚ (PiTower.tetration (r : ℝ) h) ∧
        (∀ N : ℤ, PiTower.tetration (r : ℝ) h ≠ (N : ℝ))) ∧
    (∀ (r : ℚ), 1 < r → (¬ ∃ m : ℤ, r = (m : ℚ)) → ∀ (N : ℤ), 2 ≤ N →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
        (E : K → Kˣ) (τ ℓ_K : K) (t : Fin h → K),
        E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
        Transcendental ℚ τ ∧ (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
        IsRationalTower E r ℓ_K h hh t ∧ t ⟨h - 1, by omega⟩ = (N : K) ∧
        LinearIndependent ℚ (ratTowerTuple ℓ_K t) ∧
        ExpFieldSchanuelLe K E (h - 2) ∧ SatisfiesSchanuelDefect K E 1 ∧
        SatisfiesStrongFourExpFull K E ∧ SatisfiesAIL K E ∧ SatisfiesLW K E ∧
        Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range (ratTowerTuple ℓ_K t) ∪
                Set.range (fun k => ((E (ratTowerTuple ℓ_K t k) : Kˣ) : K)))) =
          ((h - 2 : ℕ) : Cardinal) ∧
        ¬ ExpFieldSchanuelLe K E (h - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ E r hr ℓ_K t h0 htow hSle
    obtain ⟨hli, htr⟩ := schanuelLe_refutes_rationalTower h0 hr hh htow hSle
    obtain ⟨hnotQ, hnotZ⟩ := schanuelAt_rationalTower_not_rat_and_ne_int hh htow hli
      (hSle (h - 1) le_rfl (ratTowerTuple ℓ_K t))
    exact ⟨hli, htr, hnotQ, hnotZ⟩
  · intro r hr hnonint hS
    obtain ⟨_, htr, hne⟩ := realSchanuelProp_implies_rat_tetration_transcendental hh hr hnonint hS
    exact ⟨htr, hne⟩
  · intro r hr hnonint N hN
    obtain ⟨K, i1, i2, i3, i4, E, τ, ℓ_K, t,
      h0, hadd, hsurj, hτ, hker, htow, htop, hli, hSle, _,
      htreq, _, hnotLe, hT1, _, _, hS4F, _, _, _, _, hAIL, _, _, _, _, hLW⟩ :=
      universal_rational_tower_cyclic_barrier h hh r hr hnonint N hN
    exact ⟨K, i1, i2, i3, i4, E, τ, ℓ_K, t,
      h0, hadd, hsurj, hτ, hker, htow, htop, hli, hSle, hT1, hS4F, hAIL, hLW,
      htreq, hnotLe⟩

/-- Specialization of `universal_rational_tower_lock1_minimality` to `h = 4` (exact rank `3`). -/
theorem rational_tower_lock1_minimality_h4 (r : ℚ) (hr : 1 < r)
    (hnonint : ¬ ∃ m : ℤ, r = (m : ℚ)) :
    (RealSchanuelProp 3 →
      Transcendental ℚ (PiTower.tetration (r : ℝ) 4) ∧
        (∀ N : ℤ, PiTower.tetration (r : ℝ) 4 ≠ (N : ℝ))) ∧
    (∀ (N : ℤ), 2 ≤ N →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
        (E : K → Kˣ) (τ ℓ_K : K) (t : Fin 4 → K),
        E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
        (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
        IsRationalTower E r ℓ_K 4 (by decide) t ∧ t ⟨3, by decide⟩ = (N : K) ∧
        ExpFieldSchanuelLe K E 2 ∧ SatisfiesStrongFourExpFull K E ∧
        ¬ ExpFieldSchanuelLe K E 3) := by
  obtain ⟨_, hpos, hbar⟩ := universal_rational_tower_lock1_minimality 4 (by decide)
  refine ⟨hpos r hr hnonint, fun N hN => ?_⟩
  obtain ⟨K, i1, i2, i3, i4, E, τ, ℓ_K, t,
    h0, hadd, hsurj, _, hker, htow, htop, _, hSle, _, hS4F, _, _, _, hnotLe⟩ :=
    hbar r hr hnonint N hN
  exact ⟨K, i1, i2, i3, i4, E, τ, ℓ_K, t, h0, hadd, hsurj, hker, htow, htop, hSle, hS4F, hnotLe⟩

/-- Specialization of `universal_rational_tower_lock1_minimality` to `h = 5` (exact rank `4`). -/
theorem rational_tower_lock1_minimality_h5 (r : ℚ) (hr : 1 < r)
    (hnonint : ¬ ∃ m : ℤ, r = (m : ℚ)) :
    (RealSchanuelProp 4 →
      Transcendental ℚ (PiTower.tetration (r : ℝ) 5) ∧
        (∀ N : ℤ, PiTower.tetration (r : ℝ) 5 ≠ (N : ℝ))) ∧
    (∀ (N : ℤ), 2 ≤ N →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
        (E : K → Kˣ) (τ ℓ_K : K) (t : Fin 5 → K),
        E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
        (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
        IsRationalTower E r ℓ_K 5 (by decide) t ∧ t ⟨4, by decide⟩ = (N : K) ∧
        ExpFieldSchanuelLe K E 3 ∧ SatisfiesStrongFourExpFull K E ∧
        ¬ ExpFieldSchanuelLe K E 4) := by
  obtain ⟨_, hpos, hbar⟩ := universal_rational_tower_lock1_minimality 5 (by decide)
  refine ⟨hpos r hr hnonint, fun N hN => ?_⟩
  obtain ⟨K, i1, i2, i3, i4, E, τ, ℓ_K, t,
    h0, hadd, hsurj, _, hker, htow, htop, _, hSle, _, hS4F, _, _, _, hnotLe⟩ :=
    hbar r hr hnonint N hN
  exact ⟨K, i1, i2, i3, i4, E, τ, ℓ_K, t, h0, hadd, hsurj, hker, htow, htop, hSle, hS4F, hnotLe⟩

/-- Specialization of `universal_rational_tower_lock1_minimality` to `h = 6` (exact rank `5`). -/
theorem rational_tower_lock1_minimality_h6 (r : ℚ) (hr : 1 < r)
    (hnonint : ¬ ∃ m : ℤ, r = (m : ℚ)) :
    (RealSchanuelProp 5 →
      Transcendental ℚ (PiTower.tetration (r : ℝ) 6) ∧
        (∀ N : ℤ, PiTower.tetration (r : ℝ) 6 ≠ (N : ℝ))) ∧
    (∀ (N : ℤ), 2 ≤ N →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
        (E : K → Kˣ) (τ ℓ_K : K) (t : Fin 6 → K),
        E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
        (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
        IsRationalTower E r ℓ_K 6 (by decide) t ∧ t ⟨5, by decide⟩ = (N : K) ∧
        ExpFieldSchanuelLe K E 4 ∧ SatisfiesStrongFourExpFull K E ∧
        ¬ ExpFieldSchanuelLe K E 5) := by
  obtain ⟨_, hpos, hbar⟩ := universal_rational_tower_lock1_minimality 6 (by decide)
  refine ⟨hpos r hr hnonint, fun N hN => ?_⟩
  obtain ⟨K, i1, i2, i3, i4, E, τ, ℓ_K, t,
    h0, hadd, hsurj, _, hker, htow, htop, _, hSle, _, hS4F, _, _, _, hnotLe⟩ :=
    hbar r hr hnonint N hN
  exact ⟨K, i1, i2, i3, i4, E, τ, ℓ_K, t, h0, hadd, hsurj, hker, htow, htop, hSle, hS4F, hnotLe⟩

/-- **Sharp Contrast at `h = 2, 3` (`n = 0` unconditional on `ℝ`, and GS in abstract fields):**
For every non-integer rational `r > 0`:
1. On `ℝ`, `^2 r = r^r` is unconditionally irrational, `^3 r = r^(r^r)` is unconditionally
   transcendental, and `^2 r ≠ N`, `^3 r ≠ N` hold unconditionally (`n = 0` Schanuel required).
2. In any char-0 exponential field `(K, E)` (`E 0 = 1`) satisfying `SatisfiesGelfondSchneider K E`,
   `^3 r` cannot be rational or integer (`E ℓ_K = r`, `t_2` algebraic irrational, `E (t_2 * ℓ_K) = t_3`). -/
theorem rational_tower_low_heights_unconditional_contrast (r : ℚ) (hr : 0 < r)
    (hnonint : ¬ ∃ m : ℤ, r = (m : ℚ)) :
    (Irrational (PiTower.tetration (r : ℝ) 2) ∧
      Transcendental ℚ (PiTower.tetration (r : ℝ) 3) ∧
      (∀ N : ℤ, PiTower.tetration (r : ℝ) 2 ≠ (N : ℝ)) ∧
      (∀ N : ℤ, PiTower.tetration (r : ℝ) 3 ≠ (N : ℝ))) ∧
    (∀ (K : Type) [Field K] [CharZero K] (E : K → Kˣ) (ℓ_K t2 t3 : K),
      E 0 = 1 → SatisfiesGelfondSchneider K E →
      r ≠ 1 → ((E ℓ_K : Kˣ) : K) = (r : K) →
      IsAlgebraic ℚ t2 → (¬ ∃ q : ℚ, (q : K) = t2) →
      ((E (t2 * ℓ_K) : Kˣ) : K) = t3 →
      Transcendental ℚ t3 ∧ (¬ ∃ q : ℚ, t3 = (q : K)) ∧ (∀ N : ℤ, t3 ≠ (N : K))) := by
  refine ⟨?_, ?_⟩
  · have hirr2 : Irrational (PiTower.tetration (r : ℝ) 2) := by
      rw [PiTower.tetration_two]
      exact PiTower.GelfondSchneiderCorollaries.t1_1a r hr hnonint
    have htr3 : Transcendental ℚ (PiTower.tetration (r : ℝ) 3) := by
      rw [PiTower.tetration_three]
      exact PiTower.GelfondSchneiderCorollaries.t1_1b r hr hnonint
    refine ⟨hirr2, htr3, ?_, ?_⟩
    · intro N hN
      exact hirr2 ⟨N, by simpa using hN.symm⟩
    · intro N hN
      apply htr3
      rw [hN]
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))
  · intro K _ _ E ℓ_K t2 t3 h0 hGS hr1 hEℓ ht2_alg ht2_irr hEt2
    have hℓ0 : ℓ_K ≠ 0 := by
      rintro rfl
      rw [h0, Units.val_one] at hEℓ
      exact hr1 (by exact_mod_cast hEℓ.symm)
    have hEr_alg : IsAlgebraic ℚ ((E ℓ_K : Kˣ) : K) := by
      rw [hEℓ]
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) r)
    have htr3 : Transcendental ℚ t3 := by
      rw [← hEt2]
      exact hGS ℓ_K t2 hℓ0 hEr_alg ht2_alg ht2_irr
    refine ⟨htr3, ?_, ?_⟩
    · rintro ⟨q, hq⟩
      apply htr3
      rw [hq]
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) q)
    · intro N hN
      apply htr3
      rw [hN]
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (N : ℚ))

/-! ## Section 4: O3 Controls (`h = 1` Unconditional / HL Contrast, Exact Defect `-1`, and Integer-Base Collapse) -/

/-- **O3 Control 1 (`h = 1`, `^1 π = π ≠ N`):**
At height `h = 1`, `^1 π = π` is already unconditionally transcendental (`n = 0`) over `ℝ`,
and in any char-0 exponential field `(K, E)` with `i_K^2 = -1` and `E (i_K * π_K) = -1` (`π_K ≠ 0`),
BOTH `ExpFieldSchanuelAt K E ![i_K * π_K]` (`n = 1`) and `SatisfiesHermiteLindemann K E` force
`Transcendental ℚ π_K` (so `π_K ≠ N`), proving `2 ≤ h` is sharp for `π`-tower barriers. -/
theorem o3_control_h1_pi_unconditional_and_hl :
    (PiTower.tetration Real.pi 1 = Real.pi ∧
      Transcendental ℚ (PiTower.tetration Real.pi 1) ∧
      (∀ N : ℤ, PiTower.tetration Real.pi 1 ≠ (N : ℝ))) ∧
    (∀ (K : Type) [Field K] [CharZero K] (E : K → Kˣ) (i_K π_K : K),
      i_K ^ 2 = -1 → ((E (i_K * π_K) : Kˣ) : K) = -1 → π_K ≠ 0 →
      (ExpFieldSchanuelAt K E ![i_K * π_K] ∨ SatisfiesHermiteLindemann K E) →
      Transcendental ℚ π_K ∧ (∀ N : ℤ, π_K ≠ (N : K))) := by
  refine ⟨⟨PiTower.tetration_one Real.pi, ?_, ?_⟩, ?_⟩
  · simpa [PiTower.tetration_one] using PiTower.transcendental_pi
  · intro N hN
    rw [PiTower.tetration_one] at hN
    apply PiTower.transcendental_pi
    rw [hN]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))
  · intro K _ _ E i_K π_K hi hE hπ0 hhyp
    have hi0 : i_K ≠ 0 := by rintro rfl; norm_num at hi
    have hialg : IsAlgebraic ℚ i_K :=
      IsAlgebraic.of_pow (n := 2) two_pos (by rw [hi]; exact isAlgebraic_one.neg)
    have htr : Transcendental ℚ π_K := by
      rcases hhyp with hS1 | hHL
      · intro hπ_alg
        have hli : LinearIndependent ℚ ![i_K * π_K] :=
          linearIndependent_unique_iff.mpr (by simpa using mul_ne_zero hi0 hπ0)
        have hge1 := hS1 hli
        have hG0 : IntermediateField.adjoin ℚ
            (Set.range ![i_K * π_K] ∪
              Set.range (fun k => ((E (![i_K * π_K] k) : Kˣ) : K))) ≤
            (algebraicClosure ℚ K).restrictScalars ℚ := by
          rw [IntermediateField.adjoin_le_iff]
          rintro x (⟨k, rfl⟩ | ⟨k, rfl⟩)
          · fin_cases k
            rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
            exact hialg.mul hπ_alg
          · fin_cases k
            change ((E (i_K * π_K) : Kˣ) : K) ∈ (algebraicClosure ℚ K).restrictScalars ℚ
            rw [hE]
            exact (algebraicClosure ℚ K).restrictScalars ℚ |>.neg_mem (one_mem _)
        have halg_ext : Algebra.IsAlgebraic ℚ
            ↥(IntermediateField.adjoin ℚ
              (Set.range ![i_K * π_K] ∪
                Set.range (fun k => ((E (![i_K * π_K] k) : Kˣ) : K)))) := by
          constructor
          intro ⟨x, hx⟩
          have hx_alg : IsAlgebraic ℚ x :=
            mem_algebraicClosure_iff.mp ((IntermediateField.mem_restrictScalars ℚ).mp (hG0 hx))
          rcases hx_alg with ⟨p, hp, hpe⟩
          refine ⟨p, hp, Subtype.ext ?_⟩
          have hcomp := Polynomial.aeval_algHom_apply
            (IntermediateField.adjoin ℚ _).val ⟨x, hx⟩ p
          simpa [hpe] using hcomp.symm
        have htr0 : Algebra.trdeg ℚ
            ↥(IntermediateField.adjoin ℚ
              (Set.range ![i_K * π_K] ∪
                Set.range (fun k => ((E (![i_K * π_K] k) : Kˣ) : K)))) = 0 := trdeg_eq_zero
        rw [htr0] at hge1
        have h10 : 1 ≤ 0 := by exact_mod_cast hge1
        omega
      · intro hπ_alg
        apply hHL (i_K * π_K) (mul_ne_zero hi0 hπ0) (hialg.mul hπ_alg)
        rw [hE]
        exact isAlgebraic_one.neg
    refine ⟨htr, fun N hN => htr ?_⟩
    rw [hN]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (N : ℚ))

/-- **O3 Control 2 (Exact Defect `-1` Verification at Critical Ranks `h + 1` and `h - 1`):**
Verifies explicitly that both universal barrier models genuinely exhibit defect `-1` at the
critical tuple `u` (`trdeg + 1 = rank`), so `¬ ExpFieldSchanuelAt K E u` and
`¬ ExpFieldSchanuelLe K E rank`, while `ExpFieldSchanuelLe K E (rank - 1)` holds. -/
theorem o3_control_exact_defect_minus_one_at_critical_rank :
    (∀ (h : ℕ), 2 ≤ h → ∀ (N : ℤ), 2 ≤ N →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
        (E : K → Kˣ) (i_K π_K ℓ_K : K) (t : Fin h → K),
        LinearIndependent ℚ (eulerPiTowerTuple i_K π_K ℓ_K t) ∧
        Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range (eulerPiTowerTuple i_K π_K ℓ_K t) ∪
                Set.range (fun k => ((E (eulerPiTowerTuple i_K π_K ℓ_K t k) : Kˣ) : K)))) =
          (h : Cardinal) ∧
        Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range (eulerPiTowerTuple i_K π_K ℓ_K t) ∪
                Set.range (fun k => ((E (eulerPiTowerTuple i_K π_K ℓ_K t k) : Kˣ) : K)))) + 1 =
          ((h + 1 : ℕ) : Cardinal) ∧
        ExpFieldSchanuelLe K E h ∧
        ¬ ExpFieldSchanuelAt K E (eulerPiTowerTuple i_K π_K ℓ_K t) ∧
        ¬ ExpFieldSchanuelLe K E (h + 1)) ∧
    (∀ (h : ℕ), 4 ≤ h → ∀ (r : ℚ), 1 < r → (¬ ∃ m : ℤ, r = (m : ℚ)) → ∀ (N : ℤ), 2 ≤ N →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
        (E : K → Kˣ) (ℓ_K : K) (t : Fin h → K),
        LinearIndependent ℚ (ratTowerTuple ℓ_K t) ∧
        Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range (ratTowerTuple ℓ_K t) ∪
                Set.range (fun k => ((E (ratTowerTuple ℓ_K t k) : Kˣ) : K)))) =
          ((h - 2 : ℕ) : Cardinal) ∧
        Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range (ratTowerTuple ℓ_K t) ∪
                Set.range (fun k => ((E (ratTowerTuple ℓ_K t k) : Kˣ) : K)))) + 1 =
          ((h - 1 : ℕ) : Cardinal) ∧
        ExpFieldSchanuelLe K E (h - 2) ∧
        ¬ ExpFieldSchanuelAt K E (ratTowerTuple ℓ_K t) ∧
        ¬ ExpFieldSchanuelLe K E (h - 1)) := by
  refine ⟨?_, ?_⟩
  · intro h hh N hN
    obtain ⟨K, i1, i2, i3, i4, E, _τ, i_K, π_K, ℓ_K, t,
      _, _, _, _, _, _, _, _, _, hli, hSle, _, htreq, hnotAt, hnotLe, _⟩ :=
      universal_pi_tower_cyclic_barrier h hh N hN
    have hdef : Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range (eulerPiTowerTuple i_K π_K ℓ_K t) ∪
            Set.range (fun k => ((E (eulerPiTowerTuple i_K π_K ℓ_K t k) : Kˣ) : K)))) + 1 =
        ((h + 1 : ℕ) : Cardinal) := by
      rw [htreq, Nat.cast_add, Nat.cast_one]
    exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ_K, t, hli, htreq, hdef, hSle, hnotAt, hnotLe⟩
  · intro h hh r hr hnonint N hN
    obtain ⟨K, i1, i2, i3, i4, E, _τ, ℓ_K, t,
      _, _, _, _, _, _, _, hli, hSle, _, htreq, hnotAt, hnotLe, _⟩ :=
      universal_rational_tower_cyclic_barrier h hh r hr hnonint N hN
    have hdef : Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range (ratTowerTuple ℓ_K t) ∪
            Set.range (fun k => ((E (ratTowerTuple ℓ_K t k) : Kˣ) : K)))) + 1 =
        ((h - 1 : ℕ) : Cardinal) := by
      rw [htreq]
      have hsucc : h - 2 + 1 = h - 1 := by omega
      exact_mod_cast hsucc
    exact ⟨K, i1, i2, i3, i4, E, ℓ_K, t, hli, htreq, hdef, hSle, hnotAt, hnotLe⟩

/-- **O3 Control 3 (Integer-Base Collapse):**
At integer base `r = 2`, `PiTower.tetration (2 : ℝ) h` is a positive integer for every height `h`,
confirming `r ∉ ℤ` is strictly required across all heights `h`. -/
theorem o3_control_rat_integer_base_collapses (h : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ PiTower.tetration (2 : ℝ) h = (M : ℝ) := by
  induction h with
  | zero => exact ⟨1, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨M, hM, hn⟩ := ih
    refine ⟨2 ^ M, Nat.one_le_two_pow, ?_⟩
    rw [PiTower.tetration_succ, hn, Real.rpow_natCast]
    push_cast; rfl

end PiTower.Staging.W7A3GeneralHeightLock1
