import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import PiTower.Verified.AsymmetricGelfondAndBarrierLw
import PiTower.Verified.BarrierModelsSatisfyAil
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.Defs
import PiTower.Verified.ExponentialFieldBarrier
import PiTower.Verified.FrozenRound4
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.IntervalBounds
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.RationalTowerBarrier
import PiTower.Verified.RationalTowers
import PiTower.Verified.RealSuperRootBarrier
import PiTower.Verified.Tet2Tet3NonInt

/-!
# Round 6 Moonshot Track `R6.M2c`: Unconditional Super-Root Irrationality (`s_N`), Transcendence Dichotomy/Trichotomy (`s_N` & `t_N`), Concrete Height-4 Rational Non-Integrality, & Lock-1 Algebraic-Base Height-3 Barrier

This module formalizes five connected moonshot results for real third and fourth super-roots
(`^3 s_N = N` and `^4 t_N = N`) and rational-base height-4 power towers:

1. **Unique Real Third & Fourth Super-Roots on `(1, ∞)`, Tight Certified Rational Enclosures, and
   Concrete Height-4 Rational Non-Integrality (`S1_SuperRootsAndBounds`):**
   - Strict monotonicity and continuity of `x ↦ PiTower.tetration x h` on `[1, ∞)` (`h ≥ 1`),
     yielding unique real super-roots `superRoot3 y > 1` (`^3 (superRoot3 y) = y`) and
     `superRoot4 y > 1` (`^4 (superRoot4 y) = y`) for every `y > 1`, with `superRoot4 y < superRoot3 y`.
   - Pure kernel-checked rational enclosures using `IntervalBounds.log_ratio_bounds` and
     `IntervalBounds.exp_taylor_bounds`:
     `1476 / 1000 < superRoot3 2 < 1477 / 1000` and `1446 / 1000 < superRoot4 2 < 1447 / 1000`.
   - Unconditional height-4 non-integrality for every rational `r ∈ (1, 1446/1000] ∪ [1447/1000, 3/2]`
     (including concrete witnesses `r ∈ {5/4, 4/3, 3/2}` via `1 < ^4(5/4) < 2`, `1 < ^4(4/3) < 2`,
     and `2 < ^4(3/2) < 3`).

2. **Unconditional Irrationality & Gelfond–Schneider Transcendence Dichotomy for ALL Real Third
   Super-Roots `s_N` (`S2_SuperRoot3Dichotomy`):**
   - `irrational_superRoot3`: for every integer `N ≥ 2` not of the form `m ^ (m ^ m)` (`m ≥ 2`),
     `Irrational (superRoot3 (N : ℝ))` holds unconditionally (in particular for `s_2 = superRoot3 2`,
     all `2 ≤ N ≤ 15`, and all `17 ≤ N < 3 ^ 27`).
   - `superRoot3_transcendental_dichotomy`: for every such `N`, unconditionally,
     `Transcendental ℚ (superRoot3 N) ∨ Transcendental ℚ (PiTower.tetration (superRoot3 N) 2)`.
   - `realSchanuel3_implies_transcendental_superRoot3`: under `RealSchanuelProp 3` (zero `iπ`),
     `Transcendental ℚ (superRoot3 N)` holds for every such `N`.

3. **Unconditional Transcendence Trichotomy for ALL Real Fourth Super-Roots `t_N`
   (`S3_SuperRoot4Trichotomy`):**
   - `superRoot4_transcendental_trichotomy`: for every integer `N ≥ 2` with
     `¬ ∃ m ≥ 2, PiTower.tetration m 4 = N` (in particular for `t_2 = superRoot4 2`, all
     `2 ≤ N ≤ 65535`, and every `N` with `t_N ∈ (3, 4)`), unconditionally:
     `Transcendental ℚ t_N ∨ Transcendental ℚ (^2 t_N) ∨ Transcendental ℚ (^3 t_N)`.
   - `realSchanuel3_implies_irrational_superRoot4`: under `RealSchanuelProp 3`, `Irrational t_N`
     (hence the trichotomy tightens to a dichotomy `Transcendental ℚ t_N ∨ Transcendental ℚ (^2 t_N)`).

4. **Lock-1 Algebraic-Base Height-3 Barrier (`S4_Lock1AlgBaseHeight3Barrier`):**
   - Explains sharply why `Irrational (superRoot3 2)` is unconditionally provable while
     `Transcendental ℚ (superRoot3 2)` hits Lock 1 (`δ = 1`): adapting the four-variable seed and
     free ELA-closure of `RationalTowerBarrier` with `α = √p` (`p` prime, `p ∤ N`, specifically
     `p = 3` for `N = 2`), we construct a countable algebraically closed char-0 exponential field
     `(K, E)` with cyclic kernel `τ ℤ`, algebraic irrational `α` (`α ^ 2 = p`), transcendental `γ`,
     `E ℓ = α`, `E (α * ℓ) = γ`, and `E (γ * ℓ) = N` satisfying `Strong4EFull + Strong4E + 4E + 5E +
     6E + LW + AIL + Defect-1 Schanuel` AND zero-defect `n`-tuple Schanuel over `ℚ` for all `n ≤ 2`.
   - `o3_sqrt2_cannot_be_third_superroot_of_two_with_std_exp_power`: proves both in abstract
     exponential fields (why `p = 2` fails at `N = 2` when `ker E = τ ℤ`) and in `(ℝ, exp)`
     (`^3 (√2) < 2`, hence `√2 < superRoot3 2`).

5. **Mandatory `O3` Witnesses (`S5_O3Witnesses`):**
   - `o3_superRoot3_sixteen_eq_two`: `superRoot3 16 = 2` (showing `¬ ∃ m ≥ 2, m^(m^m) = N` is
     strictly required in `irrational_superRoot3` and `superRoot3_transcendental_dichotomy`).
   - `o3_superRoot4_65536_eq_two`: `superRoot4 65536 = 2` with `^2 t = 4`, `^3 t = 16` (showing
     `¬ ∃ m ≥ 2, ^4 m = N` is strictly required in `superRoot4_transcendental_trichotomy`).

## O5 Novelty & Evidence Ledger (dated check 2026-11-29)
- Super-root existence/uniqueness, certified enclosures for `s_2` & `t_2`, concrete rational height-4
  non-integrality intervals, unconditional `s_N` irrationality & dichotomy, unconditional `t_N`
  trichotomy, Lock-1 algebraic-base height-3 ELA-field barrier, and `O3` witnesses:
  **first formalization** (conditional `RealSchanuelProp 3` reductions tagged
  `restatement (conditional)` with zero unconditional breakthrough credit).
- Prior art: A. O. Gel'fond (1934), Th. Schneider (1934), M. Waldschmidt (2000), B. Zilber (2005).
- Evidence class: **Lean kernel**. External / Human Gate: **no**. No `new mathematics` claim.
-/

namespace PiTower.MoonshotSuperRootDichotomyAndBounds

open scoped Cardinal Polynomial
open Finset PiTower.FrozenRound4 PiTower.ExponentialFieldBarrier PiTower.RationalTowerBarrier
  PiTower.BarrierModelsSatisfyAil PiTower.AsymmetricGelfondAndBarrierLw
  PiTower.BarrierSchanuelDefectAndEulerGs PiTower.MoonshotFourExpAndTowerReductions

/-! ## Section 1: Unique Real Third & Fourth Super-Roots, Tight Enclosures & Small-Rational `^4 r ∉ ℤ` -/

section S1_SuperRootsAndBounds

/-- `PiTower.FrozenRound4.tetration` agrees identically with `PiTower.tetration`. -/
theorem tetration_r4_eq_defs (x : ℝ) :
    ∀ h : ℕ, PiTower.FrozenRound4.tetration x h = PiTower.tetration x h
  | 0 => rfl
  | h + 1 => by
    simp only [PiTower.FrozenRound4.tetration, PiTower.tetration, tetration_r4_eq_defs x h]

/-- `PiTower.tetration 1 h = 1` for every height `h`. -/
theorem tetration_one_base : ∀ h : ℕ, PiTower.tetration (1 : ℝ) h = 1
  | 0 => rfl
  | h + 1 => by
    simp [PiTower.tetration_succ, tetration_one_base h]

/-- Strict monotonicity of `x ↦ PiTower.tetration x h` on `[1, ∞)` for every height `h ≥ 1`. -/
theorem tetration_strictMonoOn_Ici_one (h : ℕ) (hh : 1 ≤ h) :
    StrictMonoOn (fun x : ℝ => PiTower.tetration x h) (Set.Ici 1) := by
  have hmono := PiTower.RealSuperRootBarrier.tetration_strictMonoOn_Ici_one h hh
  intro x hx y hy hxy
  simpa only [tetration_r4_eq_defs] using hmono hx hy hxy

/-- Continuity of `x ↦ PiTower.tetration x h` on `(0, ∞)` for every height `h`. -/
theorem continuousOn_tetration_Ioi_zero (h : ℕ) :
    ContinuousOn (fun x : ℝ => PiTower.tetration x h) (Set.Ioi 0) := by
  have hcont := PiTower.RealSuperRootBarrier.continuousOn_tetration_Ioi_zero h
  simpa only [tetration_r4_eq_defs] using hcont

/-- Strict monotonicity of `x ↦ PiTower.tetration x 3` on `[1, ∞)`. -/
theorem tetration_three_strictMonoOn_Ici_one :
    StrictMonoOn (fun x : ℝ => PiTower.tetration x 3) (Set.Ici 1) :=
  tetration_strictMonoOn_Ici_one 3 (by decide)

/-- Continuity of `x ↦ PiTower.tetration x 3` on `[1, ∞)`. -/
theorem tetration_three_continuousOn_Ici_one :
    ContinuousOn (fun x : ℝ => PiTower.tetration x 3) (Set.Ici 1) :=
  (continuousOn_tetration_Ioi_zero 3).mono (Set.Ici_subset_Ioi.mpr zero_lt_one)

/-- Strict monotonicity of `x ↦ PiTower.tetration x 4` on `[1, ∞)`. -/
theorem tetration_four_strictMonoOn_Ici_one :
    StrictMonoOn (fun x : ℝ => PiTower.tetration x 4) (Set.Ici 1) :=
  tetration_strictMonoOn_Ici_one 4 (by decide)

/-- Continuity of `x ↦ PiTower.tetration x 4` on `[1, ∞)`. -/
theorem tetration_four_continuousOn_Ici_one :
    ContinuousOn (fun x : ℝ => PiTower.tetration x 4) (Set.Ici 1) :=
  (continuousOn_tetration_Ioi_zero 4).mono (Set.Ici_subset_Ioi.mpr zero_lt_one)

/-- For every height `h ≥ 1` and every real `y > 1`, there exists a unique real `x > 1`
satisfying `PiTower.tetration x h = y`. -/
theorem existsUnique_superRoot {h : ℕ} (hh : 1 ≤ h) {y : ℝ} (hy : 1 < y) :
    ∃! x : ℝ, 1 < x ∧ PiTower.tetration x h = y := by
  have hcont : ContinuousOn (fun x : ℝ => PiTower.tetration x h) (Set.Icc 1 y) :=
    (continuousOn_tetration_Ioi_zero h).mono fun x hx => lt_of_lt_of_le zero_lt_one hx.1
  have hmono : StrictMonoOn (fun x : ℝ => PiTower.tetration x h) (Set.Ici 1) :=
    tetration_strictMonoOn_Ici_one h hh
  have hle_y : y ≤ PiTower.tetration y h := by
    have h1 := (PiTower.tetration_strictMono_nat hy).monotone hh
    simpa [PiTower.tetration_one] using h1
  have hmem : y ∈ Set.Icc (PiTower.tetration (1 : ℝ) h) (PiTower.tetration y h) := by
    rw [tetration_one_base h]
    exact ⟨hy.le, hle_y⟩
  obtain ⟨x, hx_icc, hx_eq⟩ := intermediate_value_Icc hy.le hcont hmem
  have hx1 : 1 < x := by
    refine lt_of_le_of_ne hx_icc.1 ?_
    intro h1
    dsimp only at hx_eq
    rw [← h1, tetration_one_base h] at hx_eq
    linarith
  refine ⟨x, ⟨hx1, hx_eq⟩, ?_⟩
  rintro z ⟨hz1, hz_eq⟩
  exact hmono.injOn hz1.le hx1.le (hz_eq.trans hx_eq.symm)

/-- The unique real third super-root `s_y > 1` satisfying `PiTower.tetration (superRoot3 y) 3 = y`
for `y > 1` (and `1` for `y ≤ 1`). -/
noncomputable def superRoot3 (y : ℝ) : ℝ :=
  if h : 1 < y then Classical.choose (existsUnique_superRoot (h := 3) (by decide) h).exists else 1

/-- The unique real fourth super-root `t_y > 1` satisfying `PiTower.tetration (superRoot4 y) 4 = y`
for `y > 1` (and `1` for `y ≤ 1`). -/
noncomputable def superRoot4 (y : ℝ) : ℝ :=
  if h : 1 < y then Classical.choose (existsUnique_superRoot (h := 4) (by decide) h).exists else 1

/-- Specification of `superRoot3 y` for every `y > 1`: `1 < superRoot3 y` and
`PiTower.tetration (superRoot3 y) 3 = y`. -/
theorem superRoot3_spec {y : ℝ} (hy : 1 < y) :
    1 < superRoot3 y ∧ PiTower.tetration (superRoot3 y) 3 = y := by
  simp only [superRoot3, hy, ↓reduceDIte]
  exact Classical.choose_spec (existsUnique_superRoot (h := 3) (by decide) hy).exists

/-- Uniqueness of `superRoot3 y` on `(1, ∞)`. -/
theorem superRoot3_unique {y x : ℝ} (hy : 1 < y) (hx : 1 < x)
    (hxy : PiTower.tetration x 3 = y) : x = superRoot3 y := by
  obtain ⟨hs1, hseq⟩ := superRoot3_spec hy
  exact tetration_three_strictMonoOn_Ici_one.injOn hx.le hs1.le (hxy.trans hseq.symm)

/-- Specification of `superRoot4 y` for every `y > 1`: `1 < superRoot4 y` and
`PiTower.tetration (superRoot4 y) 4 = y`. -/
theorem superRoot4_spec {y : ℝ} (hy : 1 < y) :
    1 < superRoot4 y ∧ PiTower.tetration (superRoot4 y) 4 = y := by
  simp only [superRoot4, hy, ↓reduceDIte]
  exact Classical.choose_spec (existsUnique_superRoot (h := 4) (by decide) hy).exists

/-- Uniqueness of `superRoot4 y` on `(1, ∞)`. -/
theorem superRoot4_unique {y x : ℝ} (hy : 1 < y) (hx : 1 < x)
    (hxy : PiTower.tetration x 4 = y) : x = superRoot4 y := by
  obtain ⟨ht1, hteq⟩ := superRoot4_spec hy
  exact tetration_four_strictMonoOn_Ici_one.injOn hx.le ht1.le (hxy.trans hteq.symm)

/-- Order characterization for `superRoot3 y`: for `a ≥ 1`, `a < superRoot3 y ↔ ^3 a < y`. -/
theorem lt_superRoot3_iff {y a : ℝ} (hy : 1 < y) (ha : 1 ≤ a) :
    a < superRoot3 y ↔ PiTower.tetration a 3 < y := by
  obtain ⟨hs1, hseq⟩ := superRoot3_spec hy
  constructor
  · intro h
    rw [← hseq]
    exact tetration_three_strictMonoOn_Ici_one ha hs1.le h
  · intro h
    by_contra hle
    push Not at hle
    have hge : y ≤ PiTower.tetration a 3 := by
      rw [← hseq]
      exact tetration_three_strictMonoOn_Ici_one.monotoneOn hs1.le ha hle
    linarith

/-- Order characterization for `superRoot3 y`: for `a ≥ 1`, `superRoot3 y < a ↔ y < ^3 a`. -/
theorem superRoot3_lt_iff {y a : ℝ} (hy : 1 < y) (ha : 1 ≤ a) :
    superRoot3 y < a ↔ y < PiTower.tetration a 3 := by
  obtain ⟨hs1, hseq⟩ := superRoot3_spec hy
  constructor
  · intro h
    rw [← hseq]
    exact tetration_three_strictMonoOn_Ici_one hs1.le ha h
  · intro h
    by_contra hle
    push Not at hle
    have hge : PiTower.tetration a 3 ≤ y := by
      rw [← hseq]
      exact tetration_three_strictMonoOn_Ici_one.monotoneOn ha hs1.le hle
    linarith

/-- Order characterization for `superRoot4 y`: for `a ≥ 1`, `a < superRoot4 y ↔ ^4 a < y`. -/
theorem lt_superRoot4_iff {y a : ℝ} (hy : 1 < y) (ha : 1 ≤ a) :
    a < superRoot4 y ↔ PiTower.tetration a 4 < y := by
  obtain ⟨ht1, hteq⟩ := superRoot4_spec hy
  constructor
  · intro h
    rw [← hteq]
    exact tetration_four_strictMonoOn_Ici_one ha ht1.le h
  · intro h
    by_contra hle
    push Not at hle
    have hge : y ≤ PiTower.tetration a 4 := by
      rw [← hteq]
      exact tetration_four_strictMonoOn_Ici_one.monotoneOn ht1.le ha hle
    linarith

/-- Order characterization for `superRoot4 y`: for `a ≥ 1`, `superRoot4 y < a ↔ y < ^4 a`. -/
theorem superRoot4_lt_iff {y a : ℝ} (hy : 1 < y) (ha : 1 ≤ a) :
    superRoot4 y < a ↔ y < PiTower.tetration a 4 := by
  obtain ⟨ht1, hteq⟩ := superRoot4_spec hy
  constructor
  · intro h
    rw [← hteq]
    exact tetration_four_strictMonoOn_Ici_one ht1.le ha h
  · intro h
    by_contra hle
    push Not at hle
    have hge : PiTower.tetration a 4 ≤ y := by
      rw [← hteq]
      exact tetration_four_strictMonoOn_Ici_one.monotoneOn ha ht1.le hle
    linarith

/-- For every `y > 1`, `superRoot4 y < superRoot3 y`. -/
theorem superRoot4_lt_superRoot3 {y : ℝ} (hy : 1 < y) : superRoot4 y < superRoot3 y := by
  obtain ⟨ht1, hteq⟩ := superRoot4_spec hy
  rw [lt_superRoot3_iff hy ht1.le]
  calc PiTower.tetration (superRoot4 y) 3
      < PiTower.tetration (superRoot4 y) 4 := PiTower.tetration_lt_succ ht1 3
    _ = y := hteq

/-- In particular, `superRoot4 2 < superRoot3 2`. -/
theorem superRoot4_two_lt_superRoot3_two : superRoot4 2 < superRoot3 2 :=
  superRoot4_lt_superRoot3 (by norm_num)

/-! ### Certified Rational Enclosures for `s_2 = superRoot3 2` and `t_2 = superRoot4 2` -/

private theorem exp_le_of_taylor6 {x b : ℝ} (hx : |x| ≤ 1)
    (hb : (∑ m ∈ range 6, x ^ m / m.factorial) + |x| ^ 6 * ((6 : ℕ).succ / ((6 : ℕ).factorial * 6)) ≤ b) :
    Real.exp x ≤ b :=
  (PiTower.exp_taylor_bounds hx (n := 6) (by decide)).2.trans hb

private theorem le_exp_of_taylor6 {x a : ℝ} (hx : |x| ≤ 1)
    (ha : a ≤ (∑ m ∈ range 6, x ^ m / m.factorial) - |x| ^ 6 * ((6 : ℕ).succ / ((6 : ℕ).factorial * 6))) :
    a ≤ Real.exp x :=
  ha.trans (PiTower.exp_taylor_bounds hx (n := 6) (by decide)).1

/-- Certified upper bound `PiTower.tetration (1476 / 1000) 3 < 2`. -/
theorem tetration_1476_div_1000_three_lt_two :
    PiTower.tetration (1476 / 1000 : ℝ) 3 < 2 := by
  have hxpos : (0 : ℝ) < 1476 / 1000 := by norm_num
  have hlog_raw := PiTower.log_ratio_bounds (a := (1476 : ℝ)) (b := 1000) (by norm_num) (by norm_num) 3
  have hlog_hi : Real.log (1476 / 1000 : ℝ) ≤ 1947 / 5000 :=
    hlog_raw.2.trans (by norm_num [Finset.sum_range_succ])
  have he2 : (1476 / 1000 : ℝ) * Real.log (1476 / 1000 : ℝ) ≤ 1437 / 2500 := by
    nlinarith
  have htet2 : PiTower.tetration (1476 / 1000 : ℝ) 2 ≤ 2221 / 1250 := by
    rw [PiTower.tetration_exp_log hxpos 1, PiTower.tetration_one]
    refine (Real.exp_le_exp.mpr he2).trans ?_
    refine exp_le_of_taylor6 (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have htet2_pos : 0 ≤ PiTower.tetration (1476 / 1000 : ℝ) 2 :=
    PiTower.tetration_nonneg hxpos 2
  have hlog_pos : 0 ≤ Real.log (1476 / 1000 : ℝ) :=
    (Real.log_pos (by norm_num)).le
  have he3 : PiTower.tetration (1476 / 1000 : ℝ) 2 * Real.log (1476 / 1000 : ℝ) ≤ 6919 / 10000 := by
    calc PiTower.tetration (1476 / 1000 : ℝ) 2 * Real.log (1476 / 1000 : ℝ)
        ≤ (2221 / 1250 : ℝ) * (1947 / 5000) := mul_le_mul htet2 hlog_hi hlog_pos (by norm_num)
      _ ≤ 6919 / 10000 := by norm_num
  have htet3 : PiTower.tetration (1476 / 1000 : ℝ) 3 ≤ 2497 / 1250 := by
    rw [PiTower.tetration_exp_log hxpos 2]
    refine (Real.exp_le_exp.mpr he3).trans ?_
    refine exp_le_of_taylor6 (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  linarith

/-- Certified lower bound `2 < PiTower.tetration (1477 / 1000) 3`. -/
theorem two_lt_tetration_1477_div_1000_three :
    (2 : ℝ) < PiTower.tetration (1477 / 1000 : ℝ) 3 := by
  have hxpos : (0 : ℝ) < 1477 / 1000 := by norm_num
  have hlog_raw := PiTower.log_ratio_bounds (a := (1477 : ℝ)) (b := 1000) (by norm_num) (by norm_num) 3
  have hlog_lo : (39 / 100 : ℝ) ≤ Real.log (1477 / 1000 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hlog_raw.1
  have he2 : (72 / 125 : ℝ) ≤ (1477 / 1000 : ℝ) * Real.log (1477 / 1000 : ℝ) := by
    nlinarith
  have htet2 : (17787 / 10000 : ℝ) ≤ PiTower.tetration (1477 / 1000 : ℝ) 2 := by
    rw [PiTower.tetration_exp_log hxpos 1, PiTower.tetration_one]
    refine le_trans ?_ (Real.exp_le_exp.mpr he2)
    refine le_exp_of_taylor6 (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have he3 : (867 / 1250 : ℝ) ≤ PiTower.tetration (1477 / 1000 : ℝ) 2 * Real.log (1477 / 1000 : ℝ) := by
    calc (867 / 1250 : ℝ)
        ≤ (17787 / 10000 : ℝ) * (39 / 100) := by norm_num
      _ ≤ PiTower.tetration (1477 / 1000 : ℝ) 2 * Real.log (1477 / 1000 : ℝ) :=
          mul_le_mul htet2 hlog_lo (by norm_num) (PiTower.tetration_nonneg hxpos 2)
  have htet3 : (4001 / 2000 : ℝ) ≤ PiTower.tetration (1477 / 1000 : ℝ) 3 := by
    rw [PiTower.tetration_exp_log hxpos 2]
    refine le_trans ?_ (Real.exp_le_exp.mpr he3)
    refine le_exp_of_taylor6 (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  linarith

/-- Certified enclosure `1476 / 1000 < superRoot3 2 < 1477 / 1000`. -/
theorem superRoot3_two_bounds :
    (1476 / 1000 : ℝ) < superRoot3 2 ∧ superRoot3 2 < 1477 / 1000 :=
  ⟨(lt_superRoot3_iff (by norm_num) (by norm_num)).mpr tetration_1476_div_1000_three_lt_two,
   (superRoot3_lt_iff (by norm_num) (by norm_num)).mpr two_lt_tetration_1477_div_1000_three⟩

/-- Certified upper bound `PiTower.tetration (1446 / 1000) 4 < 2`. -/
theorem tetration_1446_div_1000_four_lt_two :
    PiTower.tetration (1446 / 1000 : ℝ) 4 < 2 := by
  have hxpos : (0 : ℝ) < 1446 / 1000 := by norm_num
  have hlog_pos : 0 ≤ Real.log (1446 / 1000 : ℝ) := (Real.log_pos (by norm_num)).le
  have hlog_raw := PiTower.log_ratio_bounds (a := (1446 : ℝ)) (b := 1000) (by norm_num) (by norm_num) 3
  have hlog_hi : Real.log (1446 / 1000 : ℝ) ≤ 3689 / 10000 :=
    hlog_raw.2.trans (by norm_num [Finset.sum_range_succ])
  have he2 : (1446 / 1000 : ℝ) * Real.log (1446 / 1000 : ℝ) ≤ 1067 / 2000 := by
    nlinarith
  have htet2 : PiTower.tetration (1446 / 1000 : ℝ) 2 ≤ 17049 / 10000 := by
    rw [PiTower.tetration_exp_log hxpos 1, PiTower.tetration_one]
    refine (Real.exp_le_exp.mpr he2).trans ?_
    refine exp_le_of_taylor6 (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have he3 : PiTower.tetration (1446 / 1000 : ℝ) 2 * Real.log (1446 / 1000 : ℝ) ≤ 629 / 1000 := by
    calc PiTower.tetration (1446 / 1000 : ℝ) 2 * Real.log (1446 / 1000 : ℝ)
        ≤ (17049 / 10000 : ℝ) * (3689 / 10000) := mul_le_mul htet2 hlog_hi hlog_pos (by norm_num)
      _ ≤ 629 / 1000 := by norm_num
  have htet3 : PiTower.tetration (1446 / 1000 : ℝ) 3 ≤ 9379 / 5000 := by
    rw [PiTower.tetration_exp_log hxpos 2]
    refine (Real.exp_le_exp.mpr he3).trans ?_
    refine exp_le_of_taylor6 (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have he4 : PiTower.tetration (1446 / 1000 : ℝ) 3 * Real.log (1446 / 1000 : ℝ) ≤ 173 / 250 := by
    calc PiTower.tetration (1446 / 1000 : ℝ) 3 * Real.log (1446 / 1000 : ℝ)
        ≤ (9379 / 5000 : ℝ) * (3689 / 10000) := mul_le_mul htet3 hlog_hi hlog_pos (by norm_num)
      _ ≤ 173 / 250 := by norm_num
  have htet4 : PiTower.tetration (1446 / 1000 : ℝ) 4 ≤ 9989 / 5000 := by
    rw [PiTower.tetration_exp_log hxpos 3]
    refine (Real.exp_le_exp.mpr he4).trans ?_
    refine exp_le_of_taylor6 (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  linarith

/-- Certified lower bound `2 < PiTower.tetration (1447 / 1000) 4`. -/
theorem two_lt_tetration_1447_div_1000_four :
    (2 : ℝ) < PiTower.tetration (1447 / 1000 : ℝ) 4 := by
  have hxpos : (0 : ℝ) < 1447 / 1000 := by norm_num
  have hlog_raw := PiTower.log_ratio_bounds (a := (1447 : ℝ)) (b := 1000) (by norm_num) (by norm_num) 3
  have hlog_lo : (1847 / 5000 : ℝ) ≤ Real.log (1447 / 1000 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hlog_raw.1
  have he2 : (1069 / 2000 : ℝ) ≤ (1447 / 1000 : ℝ) * Real.log (1447 / 1000 : ℝ) := by
    nlinarith
  have htet2 : (3413 / 2000 : ℝ) ≤ PiTower.tetration (1447 / 1000 : ℝ) 2 := by
    rw [PiTower.tetration_exp_log hxpos 1, PiTower.tetration_one]
    refine le_trans ?_ (Real.exp_le_exp.mpr he2)
    refine le_exp_of_taylor6 (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have he3 : (6303 / 10000 : ℝ) ≤ PiTower.tetration (1447 / 1000 : ℝ) 2 * Real.log (1447 / 1000 : ℝ) := by
    calc (6303 / 10000 : ℝ)
        ≤ (3413 / 2000 : ℝ) * (1847 / 5000) := by norm_num
      _ ≤ PiTower.tetration (1447 / 1000 : ℝ) 2 * Real.log (1447 / 1000 : ℝ) :=
          mul_le_mul htet2 hlog_lo (by norm_num) (PiTower.tetration_nonneg hxpos 2)
  have htet3 : (18779 / 10000 : ℝ) ≤ PiTower.tetration (1447 / 1000 : ℝ) 3 := by
    rw [PiTower.tetration_exp_log hxpos 2]
    refine le_trans ?_ (Real.exp_le_exp.mpr he3)
    refine le_exp_of_taylor6 (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have he4 : (867 / 1250 : ℝ) ≤ PiTower.tetration (1447 / 1000 : ℝ) 3 * Real.log (1447 / 1000 : ℝ) := by
    calc (867 / 1250 : ℝ)
        ≤ (18779 / 10000 : ℝ) * (1847 / 5000) := by norm_num
      _ ≤ PiTower.tetration (1447 / 1000 : ℝ) 3 * Real.log (1447 / 1000 : ℝ) :=
          mul_le_mul htet3 hlog_lo (by norm_num) (PiTower.tetration_nonneg hxpos 3)
  have htet4 : (4001 / 2000 : ℝ) ≤ PiTower.tetration (1447 / 1000 : ℝ) 4 := by
    rw [PiTower.tetration_exp_log hxpos 3]
    refine le_trans ?_ (Real.exp_le_exp.mpr he4)
    refine le_exp_of_taylor6 (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  linarith

/-- Certified enclosure `1446 / 1000 < superRoot4 2 < 1447 / 1000`. -/
theorem superRoot4_two_bounds :
    (1446 / 1000 : ℝ) < superRoot4 2 ∧ superRoot4 2 < 1447 / 1000 :=
  ⟨(lt_superRoot4_iff (by norm_num) (by norm_num)).mpr tetration_1446_div_1000_four_lt_two,
   (superRoot4_lt_iff (by norm_num) (by norm_num)).mpr two_lt_tetration_1447_div_1000_four⟩

/-! ### Elementary Rational-Power Upper Bound `^4 (3/2) < 3` & Concrete Small-Rational `^4 r ∉ ℤ` -/

/-- Pure rational-power proof that `PiTower.tetration (3 / 2) 4 < 3`:
`(3/2)^(3/2) < 2` (since `27/8 < 4`), hence `^3(3/2) < (3/2)^2 = 9/4`, hence
`^4(3/2) < (3/2)^(9/4) < 3` (since `3^9 / 2^9 = 19683 / 512 < 81 = 3^4`). -/
theorem tetration_three_div_two_four_lt_three :
    PiTower.tetration (3 / 2 : ℝ) 4 < 3 := by
  have h32_pos : (0 : ℝ) < 3 / 2 := by norm_num
  have h32_gt1 : (1 : ℝ) < 3 / 2 := by norm_num
  -- Step 1: `(3/2)^(3/2) < 2`
  have htet2_lt2 : PiTower.tetration (3 / 2 : ℝ) 2 < 2 := by
    rw [PiTower.tetration_two]
    have hsq : ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) < (2 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h32_pos.le]
      have hexp : (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      norm_num
    nlinarith [Real.rpow_pos_of_pos h32_pos (3 / 2 : ℝ)]
  -- Step 2: `^3(3/2) < (3/2)^2 = 9/4`
  have htet3_lt : PiTower.tetration (3 / 2 : ℝ) 3 < 9 / 4 := by
    rw [PiTower.tetration_succ]
    calc (3 / 2 : ℝ) ^ PiTower.tetration (3 / 2 : ℝ) 2
        < (3 / 2 : ℝ) ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt h32_gt1 htet2_lt2
      _ = 9 / 4 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
  -- Step 3: `^4(3/2) < (3/2)^(9/4) < 3`
  have htet4_lt_pow : PiTower.tetration (3 / 2 : ℝ) 4 < (3 / 2 : ℝ) ^ (9 / 4 : ℝ) := by
    rw [PiTower.tetration_succ]
    exact Real.rpow_lt_rpow_of_exponent_lt h32_gt1 htet3_lt
  have hpow_lt3 : (3 / 2 : ℝ) ^ (9 / 4 : ℝ) < 3 := by
    have h4 : ((3 / 2 : ℝ) ^ (9 / 4 : ℝ)) ^ (4 : ℕ) < (3 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h32_pos.le]
      have hexp : (9 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((9 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      norm_num
    by_contra hle
    push Not at hle
    have hge : (3 : ℝ) ^ (4 : ℕ) ≤ ((3 / 2 : ℝ) ^ (9 / 4 : ℝ)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hle 4
    linarith
  exact lt_trans htet4_lt_pow hpow_lt3

/-- Every rational `r ∈ (1, 1446 / 1000]` satisfies `1 < ^4 r < 2`. -/
theorem tetration_four_bounds_of_Ioc_1446 {r : ℚ} (hr1 : 1 < r) (hrhi : r ≤ 1446 / 1000) :
    (1 : ℝ) < PiTower.tetration (r : ℝ) 4 ∧ PiTower.tetration (r : ℝ) 4 < 2 := by
  have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hrhi_R : (r : ℝ) ≤ 1446 / 1000 := by
    have hq : (r : ℝ) ≤ ((1446 / 1000 : ℚ) : ℝ) := by exact_mod_cast hrhi
    simpa using hq
  refine ⟨PiTower.one_lt_tetration hr1_R (by decide), ?_⟩
  exact lt_of_le_of_lt
    (tetration_four_strictMonoOn_Ici_one.monotoneOn hr1_R.le (by norm_num) hrhi_R)
    tetration_1446_div_1000_four_lt_two

/-- Unconditional height-4 non-integrality for every rational `r ∈ (1, 1446 / 1000]`. -/
theorem tetration_four_not_int_of_Ioc_1446 {r : ℚ} (hr1 : 1 < r) (hrhi : r ≤ 1446 / 1000) :
    ¬ ∃ N : ℤ, PiTower.tetration (r : ℝ) 4 = (N : ℝ) := by
  obtain ⟨hlo, hhi⟩ := tetration_four_bounds_of_Ioc_1446 hr1 hrhi
  exact PiTower.not_exists_int_of_strict_bracket (k := 1) (by simpa using hlo) (by simpa using hhi)

/-- Every rational `r ∈ [1447 / 1000, 3 / 2]` satisfies `2 < ^4 r < 3`. -/
theorem tetration_four_bounds_of_Icc_1447_three_half {r : ℚ} (hrlo : 1447 / 1000 ≤ r)
    (hrhi : r ≤ 3 / 2) :
    (2 : ℝ) < PiTower.tetration (r : ℝ) 4 ∧ PiTower.tetration (r : ℝ) 4 < 3 := by
  have hrlo_R : (1447 / 1000 : ℝ) ≤ (r : ℝ) := by
    have hq : ((1447 / 1000 : ℚ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrlo
    simpa using hq
  have hrhi_R : (r : ℝ) ≤ 3 / 2 := by
    have hq : (r : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) := by exact_mod_cast hrhi
    simpa using hq
  have hr1_R : (1 : ℝ) ≤ (r : ℝ) := by linarith
  refine ⟨lt_of_lt_of_le two_lt_tetration_1447_div_1000_four
    (tetration_four_strictMonoOn_Ici_one.monotoneOn (by norm_num) hr1_R hrlo_R), ?_⟩
  exact lt_of_le_of_lt
    (tetration_four_strictMonoOn_Ici_one.monotoneOn hr1_R (by norm_num) hrhi_R)
    tetration_three_div_two_four_lt_three

/-- Unconditional height-4 non-integrality for every rational `r ∈ [1447 / 1000, 3 / 2]`. -/
theorem tetration_four_not_int_of_Icc_1447_three_half {r : ℚ} (hrlo : 1447 / 1000 ≤ r)
    (hrhi : r ≤ 3 / 2) :
    ¬ ∃ N : ℤ, PiTower.tetration (r : ℝ) 4 = (N : ℝ) := by
  obtain ⟨hlo, hhi⟩ := tetration_four_bounds_of_Icc_1447_three_half hrlo hrhi
  exact PiTower.not_exists_int_of_strict_bracket (k := 2) (by simpa using hlo) (by simpa using hhi)

/-- Concrete rational enclosure `1 < ^4 (5 / 4) < 2`. -/
theorem tetration_five_div_four_four_bounds :
    (1 : ℝ) < PiTower.tetration (5 / 4 : ℝ) 4 ∧ PiTower.tetration (5 / 4 : ℝ) 4 < 2 := by
  simpa using tetration_four_bounds_of_Ioc_1446 (r := 5 / 4) (by norm_num) (by norm_num)

/-- Unconditional height-4 non-integrality at `r = 5 / 4`. -/
theorem tetration_five_div_four_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (5 / 4 : ℝ) 4 = (N : ℝ) := by
  simpa using tetration_four_not_int_of_Ioc_1446 (r := 5 / 4) (by norm_num) (by norm_num)

/-- Concrete rational enclosure `1 < ^4 (4 / 3) < 2`. -/
theorem tetration_four_div_three_four_bounds :
    (1 : ℝ) < PiTower.tetration (4 / 3 : ℝ) 4 ∧ PiTower.tetration (4 / 3 : ℝ) 4 < 2 := by
  simpa using tetration_four_bounds_of_Ioc_1446 (r := 4 / 3) (by norm_num) (by norm_num)

/-- Unconditional height-4 non-integrality at `r = 4 / 3`. -/
theorem tetration_four_div_three_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (4 / 3 : ℝ) 4 = (N : ℝ) := by
  simpa using tetration_four_not_int_of_Ioc_1446 (r := 4 / 3) (by norm_num) (by norm_num)

/-- Concrete rational enclosure `2 < ^4 (3 / 2) < 3`. -/
theorem tetration_three_div_two_four_bounds :
    (2 : ℝ) < PiTower.tetration (3 / 2 : ℝ) 4 ∧ PiTower.tetration (3 / 2 : ℝ) 4 < 3 := by
  simpa using tetration_four_bounds_of_Icc_1447_three_half (r := 3 / 2) (by norm_num) (by norm_num)

/-- Unconditional height-4 non-integrality at `r = 3 / 2`. -/
theorem tetration_three_div_two_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (3 / 2 : ℝ) 4 = (N : ℝ) := by
  simpa using tetration_four_not_int_of_Icc_1447_three_half (r := 3 / 2) (by norm_num) (by norm_num)

end S1_SuperRootsAndBounds

/-! ## Section 2: Unconditional Irrationality & Transcendence Dichotomy for ALL Real Third Super-Roots `s_N` -/

section S2_SuperRoot3Dichotomy

/-- For any natural `k`, `PiTower.tetration (k : ℝ) 3 = ((k ^ (k ^ k) : ℕ) : ℝ)`. -/
theorem tetration_nat_three (k : ℕ) :
    PiTower.tetration (k : ℝ) 3 = ((k ^ (k ^ k) : ℕ) : ℝ) := by
  rw [PiTower.tetration_three, Real.rpow_natCast, ← Nat.cast_pow, Real.rpow_natCast, Nat.cast_pow]

/-- **Unconditional Irrationality of ALL Real Third Super-Roots `s_N`:**
For every integer `N ≥ 2` not of the form `m ^ (m ^ m)` (`m ≥ 2`), the unique real solution
`s_N = superRoot3 N > 1` of `s ^ (s ^ s) = N` is unconditionally irrational. -/
theorem irrational_superRoot3 (N : ℕ) (hN : 2 ≤ N)
    (hno : ¬ ∃ m : ℕ, 2 ≤ m ∧ m ^ (m ^ m) = N) :
    Irrational (superRoot3 (N : ℝ)) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  obtain ⟨hs1, hstet⟩ := superRoot3_spec hN1
  rintro ⟨r, hr_eq⟩
  have hr1_R : (1 : ℝ) < (r : ℝ) := by rw [hr_eq]; exact hs1
  have hr1 : (1 : ℚ) < r := by exact_mod_cast hr1_R
  have hr_pos : (0 : ℚ) < r := lt_trans zero_lt_one hr1
  by_cases hint : ∃ m : ℤ, r = (m : ℚ)
  · rcases hint with ⟨m, rfl⟩
    have hm_gt1 : (1 : ℤ) < m := by exact_mod_cast hr1
    let k : ℕ := m.toNat
    have hk2 : 2 ≤ k := by omega
    have hkm : (k : ℤ) = m := Int.toNat_of_nonneg (by omega)
    have hkr : (k : ℝ) = superRoot3 (N : ℝ) := by
      rw [← hr_eq]
      exact_mod_cast hkm
    rw [← hkr, tetration_nat_three] at hstet
    exact hno ⟨k, hk2, by exact_mod_cast hstet⟩
  · have htr : Transcendental ℚ ((r : ℝ) ^ ((r : ℝ) ^ (r : ℝ))) :=
      PiTower.GelfondSchneiderCorollaries.t1_1b r hr_pos hint
    rw [← PiTower.tetration_three, hr_eq, hstet] at htr
    exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ)))

/-- **Unconditional Irrationality of `s_2 = superRoot3 2`** (`s_2 ^ (s_2 ^ s_2) = 2`). -/
theorem irrational_superRoot3_two : Irrational (superRoot3 2) := by
  have h := irrational_superRoot3 2 le_rfl (by
    rintro ⟨m, hm2, hm_eq⟩
    have hge : 16 ≤ m ^ (m ^ m) := by
      calc 16 = 2 ^ (2 ^ 2) := by norm_num
        _ ≤ 2 ^ (m ^ m) := Nat.pow_le_pow_right (by decide)
            (le_trans (Nat.pow_le_pow_left hm2 2) (Nat.pow_le_pow_right (by omega) hm2))
        _ ≤ m ^ (m ^ m) := Nat.pow_le_pow_left hm2 _
    omega)
  simpa using h

/-- Uniform irrationality of `superRoot3 N` across the entire low range `2 ≤ N ≤ 15`. -/
theorem irrational_superRoot3_range_low (N : ℕ) (h2 : 2 ≤ N) (h15 : N ≤ 15) :
    Irrational (superRoot3 (N : ℝ)) := by
  refine irrational_superRoot3 N h2 ?_
  rintro ⟨m, hm2, hm_eq⟩
  have hge : 16 ≤ m ^ (m ^ m) := by
    calc 16 = 2 ^ (2 ^ 2) := by norm_num
      _ ≤ 2 ^ (m ^ m) := Nat.pow_le_pow_right (by decide)
          (le_trans (Nat.pow_le_pow_left hm2 2) (Nat.pow_le_pow_right (by omega) hm2))
      _ ≤ m ^ (m ^ m) := Nat.pow_le_pow_left hm2 _
  omega

/-- Uniform irrationality of `superRoot3 N` across the entire gap `17 ≤ N < 3 ^ 27`
(`7,625,597,484,987`). -/
theorem irrational_superRoot3_range_mid (N : ℕ) (h17 : 17 ≤ N) (hhi : N < 3 ^ 27) :
    Irrational (superRoot3 (N : ℝ)) := by
  refine irrational_superRoot3 N (by omega) ?_
  rintro ⟨m, hm2, hm_eq⟩
  by_cases hm3 : m = 2
  · subst hm3; norm_num at hm_eq; omega
  · have hm_ge3 : 3 ≤ m := by omega
    have hge : 3 ^ 27 ≤ m ^ (m ^ m) := by
      calc 3 ^ 27 = 3 ^ (3 ^ 3) := by norm_num
        _ ≤ 3 ^ (m ^ m) := Nat.pow_le_pow_right (by decide)
            (le_trans (Nat.pow_le_pow_left hm_ge3 3) (Nat.pow_le_pow_right (by omega) hm_ge3))
        _ ≤ m ^ (m ^ m) := Nat.pow_le_pow_left hm_ge3 _
    omega

/-- **Unconditional Gelfond–Schneider Transcendence Dichotomy for ALL Real Third Super-Roots `s_N`:**
For every integer `N ≥ 2` not of the form `m ^ (m ^ m)` (`m ≥ 2`), unconditionally (zero conjectures),
at least one of `s_N` or `s_N ^ s_N = ^2 s_N` is transcendental over `ℚ`. -/
theorem superRoot3_transcendental_dichotomy (N : ℕ) (hN : 2 ≤ N)
    (hno : ¬ ∃ m : ℕ, 2 ≤ m ∧ m ^ (m ^ m) = N) :
    Transcendental ℚ (superRoot3 (N : ℝ)) ∨
      Transcendental ℚ (PiTower.tetration (superRoot3 (N : ℝ)) 2) := by
  by_cases halg : IsAlgebraic ℚ (superRoot3 (N : ℝ))
  · right
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hs1 : 1 < superRoot3 (N : ℝ) := (superRoot3_spec hN1).1
    have hirr : Irrational (superRoot3 (N : ℝ)) := irrational_superRoot3 N hN hno
    rw [PiTower.tetration_two]
    exact PiTower.gelfond_schneider_real (superRoot3 (N : ℝ)) (superRoot3 (N : ℝ))
      (lt_trans zero_lt_one hs1) hs1.ne' halg halg hirr
  · exact Or.inl halg

/-- Concrete specialization: unconditionally, at least one of `s_2` or `s_2 ^ s_2` is
transcendental over `ℚ`. -/
theorem superRoot3_two_transcendental_dichotomy :
    Transcendental ℚ (superRoot3 2) ∨ Transcendental ℚ (PiTower.tetration (superRoot3 2) 2) := by
  have h := superRoot3_transcendental_dichotomy 2 le_rfl (by
    rintro ⟨m, hm2, hm_eq⟩
    have hge : 16 ≤ m ^ (m ^ m) := by
      calc 16 = 2 ^ (2 ^ 2) := by norm_num
        _ ≤ 2 ^ (m ^ m) := Nat.pow_le_pow_right (by decide)
            (le_trans (Nat.pow_le_pow_left hm2 2) (Nat.pow_le_pow_right (by omega) hm2))
        _ ≤ m ^ (m ^ m) := Nat.pow_le_pow_left hm2 _
    omega)
  simpa using h

/-- **Pointwise Real 3-Tuple Schanuel Implies `Transcendental ℚ (superRoot3 N)`
(`restatement (conditional)`):** zero `iπ` required! -/
theorem realSchanuelAt3_implies_transcendental_superRoot3 (N : ℕ) (hN : 2 ≤ N)
    (hno : ¬ ∃ m : ℕ, 2 ≤ m ∧ m ^ (m ^ m) = N)
    (hS3 : RealSchanuelAt
      ![Real.log (superRoot3 (N : ℝ)),
        superRoot3 (N : ℝ) * Real.log (superRoot3 (N : ℝ)),
        PiTower.tetration (superRoot3 (N : ℝ)) 2 * Real.log (superRoot3 (N : ℝ))]) :
    Transcendental ℚ (superRoot3 (N : ℝ)) := by
  intro halg
  set s : ℝ := superRoot3 (N : ℝ)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  obtain ⟨hs1, hstet⟩ := superRoot3_spec hN1
  have hs_pos : 0 < s := lt_trans zero_lt_one hs1
  have hlogs_ne : Real.log s ≠ 0 := (Real.log_pos hs1).ne'
  have hirr : Irrational s := irrational_superRoot3 N hN hno
  have hs2_tr : Transcendental ℚ (PiTower.tetration s 2) := by
    rw [PiTower.tetration_two]
    exact PiTower.gelfond_schneider_real s s hs_pos hs1.ne' halg halg hirr
  -- 1. `![1, s, ^2 s]` is `ℚ`-linearly independent, hence so is `z = ![log s, s log s, (^2 s) log s]`.
  have hbase : LinearIndependent ℚ ![(1 : ℝ), s, PiTower.tetration s 2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) + (g 1 : ℝ) * s + (g 2 : ℝ) * PiTower.tetration s 2 = 0 := by
      simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
    have hg2 : g 2 = 0 := by
      by_contra h2
      have h2R : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h2
      apply hs2_tr
      have heq : PiTower.tetration s 2 = -((g 0 : ℝ) + (g 1 : ℝ) * s) * (g 2 : ℝ)⁻¹ := by
        field_simp [h2R]; linarith
      rw [heq]
      have ha0 : IsAlgebraic ℚ (g 0 : ℝ) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (g 0))
      have ha1 : IsAlgebraic ℚ (g 1 : ℝ) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (g 1))
      have ha2 : IsAlgebraic ℚ (g 2 : ℝ) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (g 2))
      exact ((ha0.add (ha1.mul halg)).neg).mul ha2.inv
    have hsum01 : (g 0 : ℝ) + (g 1 : ℝ) * s = 0 := by
      rw [hg2, Rat.cast_zero, zero_mul, add_zero] at hsum; exact hsum
    have hg1 : g 1 = 0 := by
      by_contra h1
      have h1R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
      apply hirr
      refine ⟨-(g 0 / g 1), ?_⟩
      push_cast; field_simp [h1R]; linarith
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hsum01
      exact Rat.cast_eq_zero.mp hsum01
    intro i; fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  let z : Fin 3 → ℝ := ![Real.log s, s * Real.log s, PiTower.tetration s 2 * Real.log s]
  have hz_li : LinearIndependent ℚ z := by
    have h := PiTower.RealSuperRootBarrier.linearIndependent_mul_right_of_ne_zero hlogs_ne hbase
    convert h using 1
    ext i; fin_cases i <;> simp [z]
  -- 2. All 6 elements of `z ∪ exp ∘ z` lie in `ℚ(s, log s, ^2 s)`, which has `trdeg ≤ 2`.
  let v : Fin 2 → ℝ := ![Real.log s, PiTower.tetration s 2]
  let L := IntermediateField.adjoin ℚ (insert s (Set.range v))
  have hs_mem : s ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hlog_mem : Real.log s ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  have hs2_mem : PiTower.tetration s 2 ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
  have hsub : IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Real.exp ∘ z)) ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hlog_mem
      · exact L.mul_mem hs_mem hlog_mem
      · exact L.mul_mem hs2_mem hlog_mem
    · simp only [Function.comp_apply]
      fin_cases i
      · change Real.exp (Real.log s) ∈ L
        rw [Real.exp_log hs_pos]; exact hs_mem
      · change Real.exp (s * Real.log s) ∈ L
        rw [mul_comm, ← Real.rpow_def_of_pos hs_pos, ← PiTower.tetration_two]; exact hs2_mem
      · change Real.exp (PiTower.tetration s 2 * Real.log s) ∈ L
        rw [← PiTower.tetration_exp_log hs_pos 2, hstet]
        exact L.natCast_mem N
  have hle2 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Real.exp ∘ z))) ≤ ((2 : ℕ) : Cardinal) := by
    have hmono := trdeg_le_of_injective (IntermediateField.inclusion hsub)
      (IntermediateField.inclusion_injective hsub)
    exact hmono.trans
      ((PiTower.RationalTowers.trdeg_adjoin_insert_le_of_isAlgebraic halg _).trans
        (PiTower.RationalTowers.trdeg_adjoin_range_real_le v))
  have hge3 := hS3 hz_li
  have h32 : (3 : ℕ) ≤ 2 := by exact_mod_cast (hge3.trans hle2)
  omega

/-- **Real 3-Variable Schanuel Implies `Transcendental ℚ (superRoot3 N)`
(`restatement (conditional)`):** zero `iπ` required! -/
theorem realSchanuel3_implies_transcendental_superRoot3 (hS3 : RealSchanuelProp 3)
    (N : ℕ) (hN : 2 ≤ N) (hno : ¬ ∃ m : ℕ, 2 ≤ m ∧ m ^ (m ^ m) = N) :
    Transcendental ℚ (superRoot3 (N : ℝ)) :=
  realSchanuelAt3_implies_transcendental_superRoot3 N hN hno (hS3 _)

/-- Concrete specialization: `RealSchanuelProp 3` implies `Transcendental ℚ (superRoot3 2)`
(`restatement (conditional)`). -/
theorem realSchanuel3_implies_transcendental_superRoot3_two (hS3 : RealSchanuelProp 3) :
    Transcendental ℚ (superRoot3 2) := by
  have h := realSchanuel3_implies_transcendental_superRoot3 hS3 2 le_rfl (by
    rintro ⟨m, hm2, hm_eq⟩
    have hge : 16 ≤ m ^ (m ^ m) := by
      calc 16 = 2 ^ (2 ^ 2) := by norm_num
        _ ≤ 2 ^ (m ^ m) := Nat.pow_le_pow_right (by decide)
            (le_trans (Nat.pow_le_pow_left hm2 2) (Nat.pow_le_pow_right (by omega) hm2))
        _ ≤ m ^ (m ^ m) := Nat.pow_le_pow_left hm2 _
    omega)
  simpa using h

end S2_SuperRoot3Dichotomy

/-! ## Section 3: Unconditional Transcendence Trichotomy for ALL Real Fourth Super-Roots `t_N` -/

section S3_SuperRoot4Trichotomy

/-- **Unconditional Transcendence Trichotomy for ALL Real Fourth Super-Roots `t_N`:**
For every integer `N ≥ 2` not of the form `PiTower.tetration m 4` (`m ≥ 2`), unconditionally
(zero conjectures!), at least one of `t_N`, `^2 t_N`, or `^3 t_N` is transcendental over `ℚ`. -/
theorem superRoot4_transcendental_trichotomy (N : ℕ) (hN : 2 ≤ N)
    (hno : ¬ ∃ m : ℕ, 2 ≤ m ∧ PiTower.tetration (m : ℝ) 4 = (N : ℝ)) :
    Transcendental ℚ (superRoot4 (N : ℝ)) ∨
      Transcendental ℚ (PiTower.tetration (superRoot4 (N : ℝ)) 2) ∨
      Transcendental ℚ (PiTower.tetration (superRoot4 (N : ℝ)) 3) := by
  set t : ℝ := superRoot4 (N : ℝ)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  obtain ⟨ht1, httet⟩ := superRoot4_spec hN1
  by_cases ht_alg : IsAlgebraic ℚ t
  · by_cases ht_irr : Irrational t
    · right; left
      rw [PiTower.tetration_two]
      exact PiTower.gelfond_schneider_real t t (lt_trans zero_lt_one ht1) ht1.ne' ht_alg ht_alg ht_irr
    · right; right
      unfold Irrational at ht_irr
      push Not at ht_irr
      rcases ht_irr with ⟨r, hr_eq⟩
      have hr1_R : (1 : ℝ) < (r : ℝ) := by rw [hr_eq]; exact ht1
      have hr1 : (1 : ℚ) < r := by exact_mod_cast hr1_R
      have hr_pos : (0 : ℚ) < r := lt_trans zero_lt_one hr1
      have hnonint : ¬ ∃ m : ℤ, r = (m : ℚ) := by
        rintro ⟨m, rfl⟩
        have hm_gt1 : (1 : ℤ) < m := by exact_mod_cast hr1
        let k : ℕ := m.toNat
        have hk2 : 2 ≤ k := by omega
        have hkm : (k : ℤ) = m := Int.toNat_of_nonneg (by omega)
        have hkt : (k : ℝ) = t := by
          rw [← hr_eq]
          exact_mod_cast hkm
        exact hno ⟨k, hk2, by rw [hkt]; exact httet⟩
      have htr := PiTower.GelfondSchneiderCorollaries.t1_1b r hr_pos hnonint
      rwa [← PiTower.tetration_three, hr_eq] at htr
  · exact Or.inl ht_alg

/-- Exact evaluation `PiTower.tetration 2 4 = 65536`. -/
theorem tetration_two_four_eq : PiTower.tetration (2 : ℝ) 4 = 65536 := by
  have h22 : PiTower.tetration (2 : ℝ) 2 = 4 := by
    rw [PiTower.tetration_two, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h23 : PiTower.tetration (2 : ℝ) 3 = 16 := by
    rw [PiTower.tetration_succ, h22, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [PiTower.tetration_succ, h23, show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- Unconditional transcendence trichotomy for `t_2 = superRoot4 2`. -/
theorem superRoot4_two_transcendental_trichotomy :
    Transcendental ℚ (superRoot4 2) ∨
      Transcendental ℚ (PiTower.tetration (superRoot4 2) 2) ∨
      Transcendental ℚ (PiTower.tetration (superRoot4 2) 3) := by
  have h := superRoot4_transcendental_trichotomy 2 le_rfl (by
    rintro ⟨m, hm2, hm_eq⟩
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hle : (65536 : ℝ) ≤ PiTower.tetration (m : ℝ) 4 := by
      rw [← tetration_two_four_eq]
      exact tetration_four_strictMonoOn_Ici_one.monotoneOn (by norm_num) hm1
        (by exact_mod_cast hm2)
    rw [hm_eq] at hle
    norm_num at hle)
  simpa using h

/-- Unconditional transcendence trichotomy for all `2 ≤ N ≤ 65535`. -/
theorem superRoot4_range_low_transcendental_trichotomy (N : ℕ) (h2 : 2 ≤ N) (hhi : N ≤ 65535) :
    Transcendental ℚ (superRoot4 (N : ℝ)) ∨
      Transcendental ℚ (PiTower.tetration (superRoot4 (N : ℝ)) 2) ∨
      Transcendental ℚ (PiTower.tetration (superRoot4 (N : ℝ)) 3) := by
  refine superRoot4_transcendental_trichotomy N h2 ?_
  rintro ⟨m, hm2, hm_eq⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hle : (65536 : ℝ) ≤ PiTower.tetration (m : ℝ) 4 := by
    rw [← tetration_two_four_eq]
    exact tetration_four_strictMonoOn_Ici_one.monotoneOn (by norm_num) hm1
      (by exact_mod_cast hm2)
  rw [hm_eq] at hle
  have hN_le : (N : ℝ) ≤ 65535 := by exact_mod_cast hhi
  linarith

/-- Unconditional transcendence trichotomy for EVERY integer `N` whose fourth super-root `t_N`
lies in `(3, 4)` (the fake-`π` interval `^4 3 < N < ^4 4`). -/
theorem superRoot4_in_three_four_transcendental_trichotomy (N : ℕ)
    (hlo : PiTower.tetration (3 : ℝ) 4 < (N : ℝ))
    (hhi : (N : ℝ) < PiTower.tetration (4 : ℝ) 4) :
    Transcendental ℚ (superRoot4 (N : ℝ)) ∨
      Transcendental ℚ (PiTower.tetration (superRoot4 (N : ℝ)) 2) ∨
      Transcendental ℚ (PiTower.tetration (superRoot4 (N : ℝ)) 3) := by
  have h3lt : (3 : ℝ) < PiTower.tetration (3 : ℝ) 4 := by
    rw [← tetration_r4_eq_defs]
    exact PiTower.RealSuperRootBarrier.three_lt_tetration_three_four
  have hN2 : 2 ≤ N := by
    have : (3 : ℝ) < (N : ℝ) := lt_trans h3lt hlo
    have hnat : 3 < N := by exact_mod_cast this
    omega
  refine superRoot4_transcendental_trichotomy N hN2 ?_
  rintro ⟨m, hm2, hm_eq⟩
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hm_eq_t : (m : ℝ) = superRoot4 (N : ℝ) := superRoot4_unique hN1 hm1 hm_eq
  have hgt3 : (3 : ℝ) < superRoot4 (N : ℝ) := (lt_superRoot4_iff hN1 (by norm_num)).mpr hlo
  have hlt4 : superRoot4 (N : ℝ) < 4 := (superRoot4_lt_iff hN1 (by norm_num)).mpr hhi
  rw [← hm_eq_t] at hgt3 hlt4
  have hm_gt3 : 3 < m := by exact_mod_cast hgt3
  have hm_lt4 : m < 4 := by exact_mod_cast hlt4
  omega

/-- **Real 3-Variable Schanuel Implies `Irrational (superRoot4 N)` (`restatement (conditional)`):**
zero `iπ` required! -/
theorem realSchanuel3_implies_irrational_superRoot4 (hS3 : RealSchanuelProp 3)
    (N : ℕ) (hN : 2 ≤ N)
    (hno : ¬ ∃ m : ℕ, 2 ≤ m ∧ PiTower.tetration (m : ℝ) 4 = (N : ℝ)) :
    Irrational (superRoot4 (N : ℝ)) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  obtain ⟨ht1, httet⟩ := superRoot4_spec hN1
  rintro ⟨r, hr_eq⟩
  have hr1_R : (1 : ℝ) < (r : ℝ) := by rw [hr_eq]; exact ht1
  have hr1 : (1 : ℚ) < r := by exact_mod_cast hr1_R
  have hnonint : ¬ ∃ m : ℤ, r = (m : ℚ) := by
    rintro ⟨m, rfl⟩
    have hm_gt1 : (1 : ℤ) < m := by exact_mod_cast hr1
    let k : ℕ := m.toNat
    have hk2 : 2 ≤ k := by omega
    have hkm : (k : ℤ) = m := Int.toNat_of_nonneg (by omega)
    have hkt : (k : ℝ) = superRoot4 (N : ℝ) := by
      rw [← hr_eq]
      exact_mod_cast hkm
    exact hno ⟨k, hk2, by rw [hkt]; exact httet⟩
  have htr : Transcendental ℚ (PiTower.tetration (r : ℝ) 4) :=
    realSchanuelAt3_implies_transcendental_tet4_rat r hr1 hnonint (hS3 _)
  rw [hr_eq, httet] at htr
  exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ)))

/-- Concrete specialization: `RealSchanuelProp 3` implies `Irrational (superRoot4 2)`
(`restatement (conditional)`). -/
theorem realSchanuel3_implies_irrational_superRoot4_two (hS3 : RealSchanuelProp 3) :
    Irrational (superRoot4 2) := by
  have h := realSchanuel3_implies_irrational_superRoot4 hS3 2 le_rfl (by
    rintro ⟨m, hm2, hm_eq⟩
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hle : (65536 : ℝ) ≤ PiTower.tetration (m : ℝ) 4 := by
      rw [← tetration_two_four_eq]
      exact tetration_four_strictMonoOn_Ici_one.monotoneOn (by norm_num) hm1
        (by exact_mod_cast hm2)
    rw [hm_eq] at hle
    norm_num at hle)
  simpa using h

/-- Under `RealSchanuelProp 3`, the fourth super-root trichotomy tightens to a dichotomy:
at least one of `t_N` or `^2 t_N` is transcendental over `ℚ` (`restatement (conditional)`). -/
theorem realSchanuel3_implies_superRoot4_transcendental_dichotomy (hS3 : RealSchanuelProp 3)
    (N : ℕ) (hN : 2 ≤ N)
    (hno : ¬ ∃ m : ℕ, 2 ≤ m ∧ PiTower.tetration (m : ℝ) 4 = (N : ℝ)) :
    Transcendental ℚ (superRoot4 (N : ℝ)) ∨
      Transcendental ℚ (PiTower.tetration (superRoot4 (N : ℝ)) 2) := by
  by_cases ht_alg : IsAlgebraic ℚ (superRoot4 (N : ℝ))
  · right
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have ht1 : 1 < superRoot4 (N : ℝ) := (superRoot4_spec hN1).1
    have hirr : Irrational (superRoot4 (N : ℝ)) :=
      realSchanuel3_implies_irrational_superRoot4 hS3 N hN hno
    rw [PiTower.tetration_two]
    exact PiTower.gelfond_schneider_real (superRoot4 (N : ℝ)) (superRoot4 (N : ℝ))
      (lt_trans zero_lt_one ht1) ht1.ne' ht_alg ht_alg hirr
  · exact Or.inl ht_alg

end S3_SuperRoot4Trichotomy

/-! ## Section 4: Lock-1 Algebraic-Base Height-3 Barrier (`lock1_superRoot3_transcendence_barrier`) -/

section S4_Lock1AlgBaseHeight3Barrier

/-- For every prime `p`, `√p` is irrational over `ℚ` (lifted to `ℂ`). -/
theorem sqrt_prime_irrational_C {p : ℕ} (hp : Nat.Prime p) :
    ∀ c : ℚ, (c : ℂ) ≠ ((Real.sqrt (p : ℝ) : ℝ) : ℂ) := by
  intro c hc
  have hR : (c : ℝ) = Real.sqrt (p : ℝ) := by
    have h' : (((c : ℝ) : ℂ)) = ((Real.sqrt (p : ℝ) : ℝ) : ℂ) := by
      simpa [Complex.ofReal_ratCast] using hc
    exact Complex.ofReal_injective h'
  exact hp.irrational_sqrt ⟨c, hR⟩

/-- Multiplicative independence of `√p` and `N` in `ℂ` whenever `p` is prime, `2 ≤ N`, and
`¬ p ∣ N.toNat`. -/
theorem sqrt_prime_zpow_mul_zpow_eq_one {p : ℕ} (hp : Nat.Prime p) {N : ℤ} (hN : 2 ≤ N)
    (hndvd : ¬ p ∣ N.toNat) {a b : ℤ}
    (h : (((Real.sqrt (p : ℝ) : ℝ) : ℂ)) ^ a * (N : ℂ) ^ b = 1) : a = 0 ∧ b = 0 := by
  let M : ℕ := N.toNat
  have hM2 : 2 ≤ M := by omega
  have hMN : (M : ℂ) = (N : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg (show (0 : ℤ) ≤ N by omega)
  have hsq : (((Real.sqrt (p : ℝ) : ℝ) : ℂ)) ^ (2 : ℕ) = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  have hsq_eq : (p : ℂ) ^ a * (M : ℂ) ^ (2 * b) = 1 := by
    have h2 := congrArg (fun z : ℂ => z ^ (2 : ℕ)) h
    simp only [mul_pow, one_pow] at h2
    have ha2 : (((Real.sqrt (p : ℝ) : ℝ) : ℂ) ^ a) ^ (2 : ℕ) = (p : ℂ) ^ a := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm a ((2 : ℕ) : ℤ), zpow_mul, zpow_natCast, hsq]
    have hb2 : ((N : ℂ) ^ b) ^ (2 : ℕ) = (M : ℂ) ^ (2 * b) := by
      rw [← hMN, ← zpow_natCast, ← zpow_mul, mul_comm b ((2 : ℕ) : ℤ)]
      simp
    rw [ha2, hb2] at h2
    exact h2
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_nat : ∀ (u v : ℕ), p ^ u = M ^ v → u = 0 ∧ v = 0 := by
    intro u v huv
    by_cases hu : u = 0
    · subst hu
      simp only [pow_zero] at huv
      have hv : v = 0 := by
        by_contra hv0
        have hge : 2 ≤ M ^ v := by
          calc 2 ≤ M := hM2
            _ = M ^ 1 := (pow_one M).symm
            _ ≤ M ^ v := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hv0)
        omega
      exact ⟨rfl, hv⟩
    · exfalso
      have hp_dvd_Mv : p ∣ M ^ v := by
        rw [← huv]
        exact dvd_pow_self p hu
      exact hndvd (hp.dvd_of_dvd_pow hp_dvd_Mv)
  have hprod_nat : ∀ (u v : ℕ), p ^ u * M ^ v = 1 → u = 0 ∧ v = 0 := by
    intro u v huv
    have hpu : p ^ u = 1 := Nat.eq_one_of_mul_eq_one_right huv
    have hMv : M ^ v = 1 := Nat.eq_one_of_mul_eq_one_left huv
    have hu : u = 0 := by
      by_contra hu0
      have hge : 2 ≤ p ^ u := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ u := Nat.pow_le_pow_right hp.pos (Nat.pos_of_ne_zero hu0)
      omega
    have hv : v = 0 := by
      by_contra hv0
      have hge : 2 ≤ M ^ v := by
        calc 2 ≤ M := hM2
          _ = M ^ 1 := (pow_one M).symm
          _ ≤ M ^ v := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hv0)
      omega
    exact ⟨hu, hv⟩
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have hnat : p ^ a.toNat * M ^ (2 * b).toNat = 1 := by
        have hC : ((p ^ a.toNat * M ^ (2 * b).toNat : ℕ) : ℂ) = (1 : ℂ) := by
          push_cast
          rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg ha,
            Int.toNat_of_nonneg (by omega)]
          exact hsq_eq
        exact_mod_cast hC
      obtain ⟨hu, hv⟩ := hprod_nat _ _ hnat
      omega
    · have hnat : p ^ a.toNat = M ^ (-(2 * b)).toNat := by
        have hC : ((p ^ a.toNat : ℕ) : ℂ) = ((M ^ (-(2 * b)).toNat : ℕ) : ℂ) := by
          push_cast
          rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg ha,
            Int.toNat_of_nonneg (by omega), zpow_neg]
          have hne : (M : ℂ) ^ (2 * b) ≠ 0 := zpow_ne_zero _ hM_ne
          exact eq_inv_of_mul_eq_one_left hsq_eq
        exact_mod_cast hC
      obtain ⟨hu, hv⟩ := hpow_nat _ _ hnat
      omega
  · by_cases hb : 0 ≤ b
    · have hnat : p ^ (-a).toNat = M ^ (2 * b).toNat := by
        have hC : ((p ^ (-a).toNat : ℕ) : ℂ) = ((M ^ (2 * b).toNat : ℕ) : ℂ) := by
          push_cast
          rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
            Int.toNat_of_nonneg (by omega), zpow_neg]
          exact (eq_inv_of_mul_eq_one_right hsq_eq).symm
        exact_mod_cast hC
      obtain ⟨hu, hv⟩ := hpow_nat _ _ hnat
      omega
    · have hnat : p ^ (-a).toNat * M ^ (-(2 * b)).toNat = 1 := by
        have hC : ((p ^ (-a).toNat * M ^ (-(2 * b)).toNat : ℕ) : ℂ) = (1 : ℂ) := by
          push_cast
          rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
            Int.toNat_of_nonneg (by omega), zpow_neg, zpow_neg, ← mul_inv, hsq_eq, inv_one]
        exact_mod_cast hC
      obtain ⟨hu, hv⟩ := hprod_nat _ _ hnat
      omega

/-- Bundled four-point algebraic-base height-3 configuration inside `ℂ`:
`gen = (λ, τ, γ, s)`, `αC = √p`, `y_C = (τ, λ, αC λ, γ λ)`,
`E₀(y_C) = (1, αC, γ, N)`, `ker E₀ = τℤ`. -/
structure AlgBase3Config (p : ℕ) (N : ℤ) where
  Ω_sub : IntermediateField ℚ ℂ
  hΩ_count : Countable ↥Ω_sub
  hΩ_algCl : ∀ z : ℂ, IsAlgebraic ↥Ω_sub z → z ∈ Ω_sub
  B₀ : IntermediateField ℚ ℂ
  hB₀_eq : B₀ = algCl ⊥
  hB₀_le : B₀ ≤ Ω_sub
  gen : Fin 4 → ℂ
  hgen_mem : ∀ i, gen i ∈ Ω_sub
  hgen_ind : AlgebraicIndependent ↥B₀ gen
  αC : ℂ
  hα_eq : αC = ((Real.sqrt (p : ℝ) : ℝ) : ℂ)
  hα_sq : αC ^ (2 : ℕ) = (p : ℂ)
  hα_ne : αC ≠ 0
  hα_B₀ : αC ∈ B₀
  hα_irr : ∀ c : ℚ, (c : ℂ) ≠ αC
  D₀ : Submodule ℚ ℂ
  hD₀_le : ∀ x ∈ D₀, x ∈ Ω_sub
  y_C : Fin 4 → ℂ
  hy_eq : y_C = ![gen 1, gen 0, αC * gen 0, gen 2 * gen 0]
  hy_ind : LinearIndependent ℚ y_C
  hD₀_eq : D₀ = Submodule.span ℚ (Set.range y_C)
  E₀ : D₀ → ℂˣ
  hE₀_zero : E₀ 0 = 1
  hE₀_add : ∀ a b : D₀, E₀ (a + b) = E₀ a * E₀ b
  hE₀_mem : ∀ a : D₀, ((E₀ a : ℂˣ) : ℂ) ∈ Ω_sub
  hE₀_y : ∀ j : Fin 4,
    ((E₀ ⟨y_C j, by rw [hD₀_eq]; exact Submodule.subset_span ⟨j, rfl⟩⟩ : ℂˣ) : ℂ) =
      ![1, αC, gen 2, (N : ℂ)] j
  hE₀_ker : ∀ d : D₀, E₀ d = 1 ↔ ∃ k : ℤ, (d : ℂ) = (k : ℂ) * gen 1
  hE₀_roots : ∀ ζ : ℂˣ, IsOfFinOrder ζ → ∃ d : D₀, E₀ d = ζ

/-- Construction of `AlgBase3Config p N` for every prime `p` and `N ≥ 2` with `¬ p ∣ N.toNat`. -/
noncomputable def buildAlgBase3Config (p : ℕ) (hp : Nat.Prime p) (N : ℤ) (hN : 2 ≤ N)
    (hndvd : ¬ p ∣ N.toNat) : AlgBase3Config p N := by
  classical
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  haveI hB₀_count : Countable ↥B₀ := by
    have : Countable ↥(⊥ : IntermediateField ℚ ℂ) := by
      have hsurj : Function.Surjective
          (fun q : ℚ => (algebraMap ℚ ↥(⊥ : IntermediateField ℚ ℂ) q)) := by
        rintro ⟨x, hx⟩
        rw [IntermediateField.mem_bot] at hx
        rcases hx with ⟨q, rfl⟩
        exact ⟨q, rfl⟩
      exact hsurj.countable
    exact countable_algCl ⊥
  have hB₀_rel : ∀ z : ℂ, IsAlgebraic ↥B₀ z → z ∈ B₀ := algCl_relAlgClosed ⊥
  have hex0 := exists_transcendental_over_countable B₀
  let g0 : ℂ := Classical.choose hex0
  have hg0 : ¬ IsAlgebraic ↥B₀ g0 := Classical.choose_spec hex0
  let F1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((B₀ : Set ℂ) ∪ {g0})
  haveI hF1_count : Countable ↥F1 :=
    countable_adjoin_rat ((Set.countable_coe_iff.mp hB₀_count).union (Set.countable_singleton g0))
  have hex1 := exists_transcendental_over_countable F1
  let g1 : ℂ := Classical.choose hex1
  have hg1 : ¬ IsAlgebraic ↥F1 g1 := Classical.choose_spec hex1
  let F2 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((B₀ : Set ℂ) ∪ {g0, g1})
  haveI hF2_count : Countable ↥F2 :=
    countable_adjoin_rat ((Set.countable_coe_iff.mp hB₀_count).union
      ((Set.countable_singleton g0).union (Set.countable_singleton g1)))
  have hex2 := exists_transcendental_over_countable F2
  let g2 : ℂ := Classical.choose hex2
  have hg2 : ¬ IsAlgebraic ↥F2 g2 := Classical.choose_spec hex2
  let F3 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((B₀ : Set ℂ) ∪ {g0, g1, g2})
  haveI hF3_count : Countable ↥F3 :=
    countable_adjoin_rat ((Set.countable_coe_iff.mp hB₀_count).union
      ((Set.countable_singleton g0).union
        ((Set.countable_singleton g1).union (Set.countable_singleton g2))))
  have hex3 := exists_transcendental_over_countable F3
  let g3 : ℂ := Classical.choose hex3
  have hg3 : ¬ IsAlgebraic ↥F3 g3 := Classical.choose_spec hex3
  let gen : Fin 4 → ℂ := ![g0, g1, g2, g3]
  have htrans_down : ∀ {L : IntermediateField ↥B₀ ℂ} {F : IntermediateField ℚ ℂ} {t : ℂ},
      L.restrictScalars ℚ ≤ F → ¬ IsAlgebraic ↥F t → ¬ IsAlgebraic ↥L t := by
    intro L F t hle hnot halg
    apply hnot
    rcases halg with ⟨q, hq_ne, hq_eval⟩
    let ι : ↥L →+* ↥F :=
      { toFun := fun x => ⟨x.1, hle x.2⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine ⟨q.map ι, Polynomial.map_ne_zero hq_ne, ?_⟩
    have hcomp : (algebraMap ↥F ℂ).comp ι = algebraMap ↥L ℂ := rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hq_eval
  have hind0 : AlgebraicIndependent ↥B₀ (![] : Fin 0 → ℂ) := by
    rw [algebraicIndependent_iff]
    intro P hP
    have hP_const : P = MvPolynomial.C (P.coeff 0) := by
      ext d; have : d = 0 := by ext i; exact Fin.elim0 i
      subst this; simp
    rw [hP_const] at hP ⊢
    simp only [MvPolynomial.aeval_C, map_eq_zero] at hP
    simp [hP]
  have hind1 : AlgebraicIndependent ↥B₀ ![g0] := by
    have heq : Fin.snoc (![] : Fin 0 → ℂ) g0 = ![g0] := by funext i; fin_cases i; rfl
    rw [← heq]
    refine algebraicIndependent_snoc_of_not_isAlgebraic hind0 ?_
    refine htrans_down ?_ hg0
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨i, _⟩)
    · exact hx
    · exact Fin.elim0 i
  have hind2 : AlgebraicIndependent ↥B₀ ![g0, g1] := by
    have heq : Fin.snoc ![g0] g1 = ![g0, g1] := by funext i; fin_cases i <;> rfl
    rw [← heq]
    refine algebraicIndependent_snoc_of_not_isAlgebraic hind1 ?_
    refine htrans_down ?_ hg1
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
    · fin_cases i; exact IntermediateField.subset_adjoin ℚ _ (Or.inr rfl)
  have hind3 : AlgebraicIndependent ↥B₀ ![g0, g1, g2] := by
    have heq : Fin.snoc ![g0, g1] g2 = ![g0, g1, g2] := by funext i; fin_cases i <;> rfl
    rw [← heq]
    refine algebraicIndependent_snoc_of_not_isAlgebraic hind2 ?_
    refine htrans_down ?_ hg2
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
    · fin_cases i
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inl rfl))
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inr rfl))
  have hgen_ind : AlgebraicIndependent ↥B₀ gen := by
    have heq : Fin.snoc ![g0, g1, g2] g3 = gen := by funext i; fin_cases i <;> rfl
    rw [← heq]
    refine algebraicIndependent_snoc_of_not_isAlgebraic hind3 ?_
    refine htrans_down ?_ hg3
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
    · fin_cases i
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inl rfl))
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inr (Or.inr rfl)))
  let Ω_sub : IntermediateField ℚ ℂ := algCl (IntermediateField.adjoin ℚ (Set.range gen))
  haveI hΩ_count : Countable ↥Ω_sub := by
    have : Countable ↥(IntermediateField.adjoin ℚ (Set.range gen)) :=
      countable_adjoin_rat (Set.countable_range gen)
    exact countable_algCl _
  have hΩ_algCl : ∀ z : ℂ, IsAlgebraic ↥Ω_sub z → z ∈ Ω_sub := algCl_relAlgClosed _
  have hB₀_le : B₀ ≤ Ω_sub := by
    intro z hz
    rw [mem_algCl_iff]
    have hz_Q : IsAlgebraic ℚ z := by
      rw [mem_algCl_iff] at hz
      rcases hz with ⟨q, hq, hqeval⟩
      let e : ↥(⊥ : IntermediateField ℚ ℂ) ≃+* ℚ :=
        (IntermediateField.botEquiv ℚ ℂ).toRingEquiv
      refine ⟨q.map e.toRingHom, Polynomial.map_ne_zero hq, ?_⟩
      have hcomp : (algebraMap ℚ ℂ).comp e.toRingHom =
          algebraMap ↥(⊥ : IntermediateField ℚ ℂ) ℂ := by
        ext x
        change ((IntermediateField.botEquiv ℚ ℂ x : ℚ) : ℂ) = (x : ℂ)
        have hx := x.2
        rw [IntermediateField.mem_bot] at hx
        rcases hx with ⟨r, hr⟩
        have hEq : x = algebraMap ℚ ↥(⊥ : IntermediateField ℚ ℂ) r := Subtype.ext hr.symm
        rw [hEq]; simp
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
      exact hqeval
    exact hz_Q.tower_top _
  have hgen_mem : ∀ i : Fin 4, gen i ∈ Ω_sub := fun i =>
    le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)
  have hgen_ne : ∀ i : Fin 4, gen i ≠ 0 := by
    intro i h0
    apply hgen_ind.transcendental i
    rw [h0]; exact isAlgebraic_zero
  -- The quadratic algebraic irrational `αC = √p`.
  let αC : ℂ := ((Real.sqrt (p : ℝ) : ℝ) : ℂ)
  have hα_sq : αC ^ (2 : ℕ) = (p : ℂ) := by
    dsimp only [αC]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  have hα_ne : αC ≠ 0 := by
    intro h0
    have hp0 : (p : ℂ) = 0 := by rw [← hα_sq, h0]; norm_num
    exact hp.ne_zero (by exact_mod_cast hp0)
  have hα_B₀ : αC ∈ B₀ := by
    refine hB₀_rel αC ?_
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rw [hα_sq]
    exact isAlgebraic_algebraMap (R := ↥B₀) (A := ℂ) (p : ↥B₀)
  have hα_irr : ∀ c : ℚ, (c : ℂ) ≠ αC := sqrt_prime_irrational_C hp
  have hα_mem : αC ∈ Ω_sub := hB₀_le hα_B₀
  let y_C : Fin 4 → ℂ := ![gen 1, gen 0, αC * gen 0, gen 2 * gen 0]
  have hy_mem : ∀ j : Fin 4, y_C j ∈ Ω_sub := by
    intro j
    fin_cases j
    · exact hgen_mem 1
    · exact hgen_mem 0
    · exact Ω_sub.mul_mem hα_mem (hgen_mem 0)
    · exact Ω_sub.mul_mem (hgen_mem 2) (hgen_mem 0)
  have hy_ind : LinearIndependent ℚ y_C := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 : ℂ) * gen 1 + (c 1 : ℂ) * gen 0 + (c 2 : ℂ) * (αC * gen 0) +
        (c 3 : ℂ) * (gen 2 * gen 0) = 0 := by
      simpa [y_C, Fin.sum_univ_four, Rat.smul_def, add_assoc] using hc
    have hc12_mem : (c 1 : ℂ) + (c 2 : ℂ) * αC ∈ B₀ :=
      B₀.add_mem (by simpa [Rat.cast_def] using B₀.algebraMap_mem (c 1))
        (B₀.mul_mem (by simpa [Rat.cast_def] using B₀.algebraMap_mem (c 2)) hα_B₀)
    let b0 : ↥B₀ := algebraMap ℚ ↥B₀ (c 0)
    let b12 : ↥B₀ := ⟨(c 1 : ℂ) + (c 2 : ℂ) * αC, hc12_mem⟩
    let b3 : ↥B₀ := algebraMap ℚ ↥B₀ (c 3)
    let P : MvPolynomial (Fin 4) ↥B₀ :=
      MvPolynomial.C b0 * MvPolynomial.X 1 + MvPolynomial.C b12 * MvPolynomial.X 0 +
        MvPolynomial.C b3 * MvPolynomial.X 2 * MvPolynomial.X 0
    have hP_eval : MvPolynomial.aeval gen P = 0 := by
      simp only [P, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      change ((c 0 : ℚ) : ℂ) * gen 1 + ((c 1 : ℂ) + (c 2 : ℂ) * αC) * gen 0 +
        ((c 3 : ℚ) : ℂ) * gen 2 * gen 0 = 0
      linear_combination hsum
    have hP0 : P = 0 := (algebraicIndependent_iff.mp hgen_ind) P hP_eval
    have hev : ∀ v : Fin 4 → ↥B₀, b0 * v 1 + b12 * v 0 + b3 * v 2 * v 0 = 0 := by
      intro v
      have h := congrArg (MvPolynomial.eval v) hP0
      simpa [P] using h
    have hc0 : c 0 = 0 := by
      have h := hev ![0, 1, 0, 0]
      simp at h
      have h' := congrArg Subtype.val h
      simpa [b0] using h'
    have hc12 : (c 1 : ℂ) + (c 2 : ℂ) * αC = 0 := by
      have h := hev ![1, 0, 0, 0]
      simp at h
      exact congrArg Subtype.val h
    have hc3 : c 3 = 0 := by
      have h := hev ![1, 0, 1, 0]
      simp [hc0, b0] at h
      have h' := congrArg Subtype.val h
      have h'' : ((c 1 : ℂ) + (c 2 : ℂ) * αC) + ((b3 : ↥B₀) : ℂ) = 0 := h'
      rw [hc12, zero_add] at h''
      simpa [b3] using h''
    have hc2 : c 2 = 0 := by
      by_contra h2
      apply hα_irr (-(c 1) / c 2)
      have h2C : (c 2 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr h2
      push_cast; field_simp; linear_combination -hc12
    have hc1 : c 1 = 0 := by
      rw [hc2] at hc12
      simpa using hc12
    intro j
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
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
  let bD₀ : Module.Basis (Fin 4) ℚ D₀ := Module.Basis.span hy_ind
  have hbD₀ : ∀ j : Fin 4, (bD₀ j : ℂ) = y_C j := fun j =>
    congrArg Subtype.val (Module.Basis.span_apply hy_ind j)
  let E_coord : (Fin 4 → ℚ) → ℂˣ := fun q =>
    qRootUnit (2 * q 0) * qPowUnit αC (q 1) * qPowUnit (gen 2) (q 2) * qPowUnit (N : ℂ) (q 3)
  let E₀ : D₀ → ℂˣ := fun d => E_coord (bD₀.repr d)
  have hE₀_val : ∀ d : D₀, ((E₀ d : ℂˣ) : ℂ) =
      qRoot (2 * bD₀.repr d 0) * qPow αC (bD₀.repr d 1) * qPow (gen 2) (bD₀.repr d 2) *
        qPow (N : ℂ) (bD₀.repr d 3) := fun _ => rfl
  have hE₀_zero : E₀ 0 = 1 := by
    apply Units.ext
    rw [hE₀_val]
    simp [qRoot_zero, qPow_zero]
  have hE₀_add : ∀ a b : D₀, E₀ (a + b) = E₀ a * E₀ b := by
    intro a b
    apply Units.ext
    change ((E₀ (a + b) : ℂˣ) : ℂ) = ((E₀ a : ℂˣ) : ℂ) * ((E₀ b : ℂˣ) : ℂ)
    rw [hE₀_val (a + b), hE₀_val a, hE₀_val b]
    simp only [map_add, Finsupp.add_apply, mul_add, qRoot_add, qPow_add]
    ring
  have hN_ne_C : (N : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hN_mem : (N : ℂ) ∈ Ω_sub := by
    have : (N : ℂ) = algebraMap ℚ ℂ (N : ℚ) := by simp
    rw [this]; exact Ω_sub.algebraMap_mem (N : ℚ)
  have hE₀_mem : ∀ d : D₀, ((E₀ d : ℂˣ) : ℂ) ∈ Ω_sub := by
    intro d
    rw [hE₀_val]
    exact Ω_sub.mul_mem (Ω_sub.mul_mem (Ω_sub.mul_mem
      (qRoot_mem_of_relAlgClosed hΩ_algCl _)
      (qPow_mem_of_relAlgClosed hΩ_algCl hα_mem hα_ne _))
      (qPow_mem_of_relAlgClosed hΩ_algCl (hgen_mem 2) (hgen_ne 2) _))
      (qPow_mem_of_relAlgClosed hΩ_algCl hN_mem hN_ne_C _)
  have hqRoot2 : qRoot 2 = 1 := (qRoot_eq_one_iff 2).mpr ⟨1, by norm_num⟩
  have hE₀_y : ∀ j : Fin 4,
      ((E₀ ⟨y_C j, Submodule.subset_span ⟨j, rfl⟩⟩ : ℂˣ) : ℂ) =
        ![1, αC, gen 2, (N : ℂ)] j := by
    intro j
    have hrepr : bD₀.repr ⟨y_C j, Submodule.subset_span ⟨j, rfl⟩⟩ = Finsupp.single j 1 := by
      have hbj : (⟨y_C j, Submodule.subset_span ⟨j, rfl⟩⟩ : D₀) = bD₀ j :=
        (Module.Basis.span_apply hy_ind j).symm
      rw [hbj, bD₀.repr_self]
    rw [hE₀_val, hrepr]
    fin_cases j <;>
      simp [qRoot_zero, qPow_zero, qPow_one hα_ne, qPow_one (hgen_ne 2),
        qPow_one hN_ne_C, hqRoot2]
  have hE₀_ker : ∀ d : D₀, E₀ d = 1 ↔ ∃ k : ℤ, (d : ℂ) = (k : ℂ) * gen 1 := by
    intro d
    let q : Fin 4 → ℚ := bD₀.repr d
    have hd_sum : (d : ℂ) = ∑ j : Fin 4, (q j : ℂ) * y_C j := by
      have h1 := congrArg (fun x : D₀ => (x : ℂ)) (bD₀.sum_repr d).symm
      rw [Submodule.coe_sum] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      change q j • (bD₀ j : ℂ) = (q j : ℂ) * y_C j
      rw [Rat.smul_def, hbD₀ j]
    constructor
    · intro h1
      have h1C : ((E₀ d : ℂˣ) : ℂ) = 1 := congrArg (fun u : ℂˣ => (u : ℂ)) h1
      let m : ℕ := ∏ j : Fin 4, (q j).den
      have hm_pos : 0 < m := Finset.prod_pos fun j _ => (q j).pos
      have hex_int : ∀ j : Fin 4, ∃ a : ℤ, (a : ℚ) = (m : ℚ) * q j := by
        intro j
        have hdvd : (q j).den ∣ m :=
          Finset.dvd_prod_of_mem (fun j' => (q j').den) (Finset.mem_univ j)
        rcases hdvd with ⟨c, hc⟩
        refine ⟨(c : ℤ) * (q j).num, ?_⟩
        rw [hc]
        have hq := Rat.mul_den_eq_num (q j)
        push_cast
        linear_combination (c : ℚ) * hq.symm
      choose a ha using hex_int
      have hpow_m : αC ^ (a 1) * gen 2 ^ (a 2) * (N : ℂ) ^ (a 3) = 1 := by
        have hpow := congrArg (fun z : ℂ => z ^ m) h1C
        simp only [one_pow] at hpow
        have hroot_m : qRoot (2 * q 0) ^ m = 1 := by
          dsimp only [qRoot]
          rw [← Complex.exp_nat_mul]
          have harg : (m : ℂ) * (((2 * q 0 : ℚ) : ℂ) * (Real.pi : ℂ) * Complex.I) =
              (a 0 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            have h0 : (a 0 : ℂ) = (m : ℂ) * (q 0 : ℂ) := by exact_mod_cast ha 0
            push_cast
            linear_combination (2 * (Real.pi : ℂ) * Complex.I) * h0.symm
          rw [harg, Complex.exp_int_mul_two_pi_mul_I]
        have hqpow_m : ∀ {w : ℂ} (_hw : w ≠ 0) (j : Fin 4), qPow w (q j) ^ m = w ^ (a j) := by
          intro w hw j
          dsimp only [qPow]
          rw [← Complex.exp_nat_mul]
          have harg : (m : ℂ) * ((q j : ℂ) * Complex.log w) = (a j : ℂ) * Complex.log w := by
            have hj : (a j : ℂ) = (m : ℂ) * (q j : ℂ) := by exact_mod_cast ha j
            linear_combination Complex.log w * hj.symm
          rw [harg, Complex.exp_int_mul, Complex.exp_log hw]
        rw [hE₀_val] at hpow
        simp only [mul_pow] at hpow
        change qRoot (2 * q 0) ^ m * qPow αC (q 1) ^ m * qPow (gen 2) (q 2) ^ m *
          qPow (N : ℂ) (q 3) ^ m = 1 at hpow
        rw [hroot_m, hqpow_m hα_ne 1, hqpow_m (hgen_ne 2) 2, hqpow_m hN_ne_C 3, one_mul] at hpow
        exact hpow
      have hc_mem : αC ^ (a 1) * (N : ℂ) ^ (a 3) ∈ B₀ := by
        have hN_B₀ : (N : ℂ) ∈ B₀ := by
          have : (N : ℂ) = algebraMap ℚ ℂ (N : ℚ) := by simp
          rw [this]; exact B₀.algebraMap_mem (N : ℚ)
        exact B₀.mul_mem (zpow_mem hα_B₀ _) (zpow_mem hN_B₀ _)
      have hc_ne : αC ^ (a 1) * (N : ℂ) ^ (a 3) ≠ 0 :=
        mul_ne_zero (zpow_ne_zero _ hα_ne) (zpow_ne_zero _ hN_ne_C)
      have ha2 : a 2 = 0 :=
        zpow_exp_eq_zero_of_transcendental (hgen_ind.transcendental 2) hc_mem hc_ne
          (by linear_combination hpow_m)
      have hαN : αC ^ (a 1) * (N : ℂ) ^ (a 3) = 1 := by
        rw [ha2, zpow_zero, mul_one] at hpow_m
        exact hpow_m
      obtain ⟨ha1, ha3⟩ := sqrt_prime_zpow_mul_zpow_eq_one hp hN hndvd hαN
      have hq_zero : ∀ j : Fin 4, a j = 0 → q j = 0 := by
        intro j haj
        have hmq := ha j
        rw [haj, Int.cast_zero] at hmq
        exact (mul_eq_zero.mp hmq.symm).resolve_left (Nat.cast_ne_zero.mpr hm_pos.ne')
      have hq1 : q 1 = 0 := hq_zero 1 ha1
      have hq2 : q 2 = 0 := hq_zero 2 ha2
      have hq3 : q 3 = 0 := hq_zero 3 ha3
      have hroot1 : qRoot (2 * q 0) = 1 := by
        rw [hE₀_val] at h1C
        change qRoot (2 * q 0) * qPow αC (q 1) * qPow (gen 2) (q 2) *
          qPow (N : ℂ) (q 3) = 1 at h1C
        rw [hq1, hq2, hq3] at h1C
        simpa [qPow_zero] using h1C
      rcases (qRoot_eq_one_iff (2 * q 0)).mp hroot1 with ⟨k, hk⟩
      have hq0 : q 0 = k := by linarith
      refine ⟨k, ?_⟩
      rw [hd_sum, Fin.sum_univ_four, hq1, hq2, hq3, hq0]
      simp [y_C]
    · rintro ⟨k, hk⟩
      have hd_eq : d = (k : ℚ) • bD₀ 0 := by
        apply Subtype.ext
        rw [hk]
        change (k : ℂ) * gen 1 = (k : ℚ) • (bD₀ 0 : ℂ)
        rw [Rat.smul_def, hbD₀ 0]
        simp [y_C]
      have hrepr : bD₀.repr d = (k : ℚ) • Finsupp.single 0 1 := by
        rw [hd_eq, map_smul, bD₀.repr_self]
      apply Units.ext
      rw [hE₀_val, hrepr]
      have hroot1 : qRoot (2 * (k : ℚ)) = 1 := (qRoot_eq_one_iff _).mpr ⟨k, rfl⟩
      simp [hroot1, qPow_zero]
  have hE₀_roots : ∀ ζ : ℂˣ, IsOfFinOrder ζ → ∃ d : D₀, E₀ d = ζ := by
    intro ζ hζ
    rcases exists_qRootUnit_of_isOfFinOrder hζ with ⟨q0, hq0⟩
    refine ⟨(q0 / 2) • bD₀ 0, ?_⟩
    apply Units.ext
    have hrepr : bD₀.repr ((q0 / 2) • bD₀ 0) = (q0 / 2) • Finsupp.single 0 1 := by
      rw [map_smul, bD₀.repr_self]
    rw [hE₀_val, hrepr]
    have hq0C := congrArg (fun u : ℂˣ => (u : ℂ)) hq0
    simp only [qRootUnit, Units.val_mk0] at hq0C
    have h2 : 2 * (q0 / 2) = q0 := by ring
    simp [qPow_zero, h2, hq0C]
  exact
    { Ω_sub := Ω_sub
      hΩ_count := hΩ_count
      hΩ_algCl := hΩ_algCl
      B₀ := B₀
      hB₀_eq := rfl
      hB₀_le := hB₀_le
      gen := gen
      hgen_mem := hgen_mem
      hgen_ind := hgen_ind
      αC := αC
      hα_eq := rfl
      hα_sq := hα_sq
      hα_ne := hα_ne
      hα_B₀ := hα_B₀
      hα_irr := hα_irr
      D₀ := D₀
      hD₀_le := hD₀_le
      y_C := y_C
      hy_eq := rfl
      hy_ind := hy_ind
      hD₀_eq := rfl
      E₀ := E₀
      hE₀_zero := hE₀_zero
      hE₀_add := hE₀_add
      hE₀_mem := hE₀_mem
      hE₀_y := hE₀_y
      hE₀_ker := hE₀_ker
      hE₀_roots := hE₀_roots }

namespace AlgBase3Config

variable {p : ℕ} {N : ℤ}

/-- Submodule `D₀` viewed inside `↥cfg.Ω_sub`. -/
noncomputable def D₀_in_Ω (cfg : AlgBase3Config p N) : Submodule ℚ ↥cfg.Ω_sub :=
  cfg.D₀.comap (Submodule.subtype (cfg.Ω_sub.toSubmodule))

/-- Partial exponential `E₀ : D₀ → Ωˣ` valued in units of `↥cfg.Ω_sub`. -/
noncomputable def E₀_in_Ω (cfg : AlgBase3Config p N) : cfg.D₀_in_Ω → (↥cfg.Ω_sub)ˣ := fun d =>
  Units.mk0 ⟨(cfg.E₀ ⟨d.1.1, d.2⟩ : ℂ), cfg.hE₀_mem ⟨d.1.1, d.2⟩⟩
    (fun h0 => (cfg.E₀ ⟨d.1.1, d.2⟩).ne_zero (congrArg Subtype.val h0))

/-- `ℚ̄ ∩ Ω` as an intermediate field of `↥cfg.Ω_sub`. -/
noncomputable def B₀_in_Ω (cfg : AlgBase3Config p N) : IntermediateField ℚ ↥cfg.Ω_sub where
  carrier := { x : ↥cfg.Ω_sub | (x : ℂ) ∈ cfg.B₀ }
  mul_mem' ha hb := cfg.B₀.mul_mem ha hb
  one_mem' := cfg.B₀.one_mem
  add_mem' ha hb := cfg.B₀.add_mem ha hb
  zero_mem' := cfg.B₀.zero_mem
  inv_mem' _ ha := cfg.B₀.inv_mem ha
  algebraMap_mem' q := cfg.B₀.algebraMap_mem q

theorem B₀_in_Ω_isAlgebraic (cfg : AlgBase3Config p N) : Algebra.IsAlgebraic ℚ ↥cfg.B₀_in_Ω := by
  have hB₀_alg_Q : ∀ x : ↥cfg.B₀, IsAlgebraic ℚ (x : ℂ) := by
    intro x
    have hx : (x : ℂ) ∈ algCl ⊥ := cfg.hB₀_eq ▸ x.2
    rw [mem_algCl_iff] at hx
    rcases hx with ⟨q, hq, hqeval⟩
    let e : ↥(⊥ : IntermediateField ℚ ℂ) ≃+* ℚ := (IntermediateField.botEquiv ℚ ℂ).toRingEquiv
    refine ⟨q.map e.toRingHom, Polynomial.map_ne_zero hq, ?_⟩
    have hcomp : (algebraMap ℚ ℂ).comp e.toRingHom =
        algebraMap ↥(⊥ : IntermediateField ℚ ℂ) ℂ := by
      ext y
      have hy := y.2
      rw [IntermediateField.mem_bot] at hy
      rcases hy with ⟨r, hr⟩
      have hEq : y = algebraMap ℚ ↥(⊥ : IntermediateField ℚ ℂ) r := Subtype.ext hr.symm
      rw [hEq]; simp [e]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hqeval
  constructor
  intro x
  rcases hB₀_alg_Q ⟨x.1.1, x.2⟩ with ⟨q, hq, hqeval⟩
  refine ⟨q, hq, ?_⟩
  apply Subtype.ext; apply Subtype.ext
  let f : ↥cfg.B₀_in_Ω →+* ℂ := cfg.Ω_sub.val.toRingHom.comp cfg.B₀_in_Ω.val.toRingHom
  have hcomp : f (Polynomial.aeval x q) = Polynomial.aeval (x.1 : ℂ) q := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  change f (Polynomial.aeval x q) = 0
  rw [hcomp, hqeval]

theorem genΩ_ind (cfg : AlgBase3Config p N) :
    AlgebraicIndependent ↥cfg.B₀_in_Ω
      (fun i : Fin 4 => (⟨cfg.gen i, cfg.hgen_mem i⟩ : ↥cfg.Ω_sub)) := by
  let Ω := ↥cfg.Ω_sub
  let eB₀ : ↥cfg.B₀ ≃ₐ[ℚ] ↥cfg.B₀_in_Ω :=
    { toFun := fun x => ⟨⟨x.1, cfg.hB₀_le x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  let genΩ : Fin 4 → Ω := fun i => ⟨cfg.gen i, cfg.hgen_mem i⟩
  rw [algebraicIndependent_iff]
  intro P hP
  let P_B₀ : MvPolynomial (Fin 4) ↥cfg.B₀ := P.map eB₀.symm.toRingHom
  have hPB0 : P_B₀ = 0 := by
    apply (algebraicIndependent_iff.mp cfg.hgen_ind) P_B₀
    let lhsH : MvPolynomial (Fin 4) ↥cfg.B₀_in_Ω →+* ℂ :=
      (MvPolynomial.aeval cfg.gen).toRingHom.comp (MvPolynomial.map eB₀.symm.toRingHom)
    let rhsH : MvPolynomial (Fin 4) ↥cfg.B₀_in_Ω →+* ℂ :=
      cfg.Ω_sub.val.toRingHom.comp (MvPolynomial.aeval genΩ).toRingHom
    have hheq : lhsH = rhsH := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [lhsH, rhsH, eB₀]; rfl
      · intro i; simp [lhsH, rhsH, genΩ]
    have h1 := congrArg (fun f => f P) hheq
    change MvPolynomial.aeval cfg.gen P_B₀ = ((MvPolynomial.aeval genΩ P : Ω) : ℂ) at h1
    rw [h1, hP]; rfl
  exact MvPolynomial.map_injective eB₀.symm.toRingHom eB₀.symm.injective
    (by simpa [P_B₀] using hPB0)

theorem y_mem (cfg : AlgBase3Config p N) (j : Fin 4) : cfg.y_C j ∈ cfg.D₀ := by
  rw [cfg.hD₀_eq]; exact Submodule.subset_span ⟨j, rfl⟩

/-- **Seed Predimension Bound:** every `ℚ`-subspace `W ≤ D₀` missing one of `λ, α λ, γ λ`
satisfies `δ_{ℚ̄}(W) ≥ 0` (discharged via the generic Jacobian lift `rat_trdeg_of_lift`). -/
theorem predim_of_not_T (cfg : AlgBase3Config p N) (hN : 2 ≤ N) :
    ∀ W : Submodule ℚ ↥cfg.Ω_sub, ∀ hW : W ≤ cfg.D₀_in_Ω,
      (∃ j : Fin 4, j ≠ 0 ∧ ∀ w ∈ W, (w : ℂ) ≠ cfg.y_C j) →
      PiTower.FrozenRound4.ZilberPredimNonnegOverQBar cfg.E₀_in_Ω W hW := by
  classical
  intro W hW hT
  let Ω := ↥cfg.Ω_sub
  let bD₀_C : Module.Basis (Fin 4) ℚ cfg.D₀ :=
    (Module.Basis.span cfg.hy_ind).map (LinearEquiv.ofEq _ _ cfg.hD₀_eq.symm)
  have hbD₀_C_apply : ∀ j : Fin 4, (bD₀_C j : ℂ) = cfg.y_C j := by
    intro j
    simp [bD₀_C, Module.Basis.span_apply]
  have : Algebra.IsAlgebraic ℚ ↥cfg.B₀_in_Ω := cfg.B₀_in_Ω_isAlgebraic
  let genΩ : Fin 4 → Ω := fun i => ⟨cfg.gen i, cfg.hgen_mem i⟩
  let B := ↥cfg.B₀_in_Ω
  have hgenΩ_ind : AlgebraicIndependent B genΩ := cfg.genΩ_ind
  let φ : FractionRing (MvPolynomial (Fin 4) B) →ₐ[B] Ω :=
    IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.mp hgenΩ_ind)
  have hφ_X : ∀ i : Fin 4, φ (algebraMap (MvPolynomial (Fin 4) B)
      (FractionRing (MvPolynomial (Fin 4) B)) (MvPolynomial.X i)) = genΩ i := by
    intro i
    dsimp only [φ]
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    exact MvPolynomial.aeval_X genΩ i
  unfold PiTower.FrozenRound4.ZilberPredimNonnegOverQBar
  rw [trdeg_adjoin_algCl_eq, ← trdeg_adjoin_of_isAlgebraic_base cfg.B₀_in_Ω]
  have : FiniteDimensional ℚ cfg.D₀ := Module.Finite.of_basis bD₀_C
  have hD_fin : Module.finrank ℚ cfg.D₀ = 4 := by
    rw [Module.finrank_eq_card_basis bD₀_C, Fintype.card_fin]
  have : FiniteDimensional ℚ W := by
    have hfd : FiniteDimensional ℚ cfg.D₀_in_Ω := by
      let eD : cfg.D₀_in_Ω ≃ₗ[ℚ] cfg.D₀ :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, cfg.hD₀_le x.1 x.2⟩, x.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact eD.symm.finiteDimensional
    exact Submodule.finiteDimensional_of_le hW
  let emb : Ω →ₗ[ℚ] ℂ := Submodule.subtype cfg.Ω_sub.toSubmodule
  have hemb_inj : Function.Injective emb := Subtype.val_injective
  let W_C : Submodule ℚ ℂ := W.map emb
  have hWC_fin : Module.finrank ℚ W_C = Module.finrank ℚ W :=
    (Submodule.equivMapOfInjective emb hemb_inj W).finrank_eq.symm
  have hWC_le : W_C ≤ cfg.D₀ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hW hw
  obtain ⟨j₀, hj₀, hj₀W⟩ := hT
  have hy_notin : cfg.y_C j₀ ∉ W_C := by
    rintro ⟨w, hw, hwe⟩
    exact hj₀W w hw hwe
  have hk : Module.finrank ℚ W < 4 := by
    by_contra hk4
    have hle : Module.finrank ℚ W_C ≤ Module.finrank ℚ cfg.D₀ := Submodule.finrank_mono hWC_le
    have hWC_eq : W_C = cfg.D₀ := Submodule.eq_of_le_of_finrank_eq hWC_le (by omega)
    exact hy_notin (hWC_eq ▸ cfg.y_mem j₀)
  let k : ℕ := Module.finrank ℚ W
  rw [← Module.finrank_eq_rank ℚ W]
  let vB : Module.Basis (Fin k) ℚ W := Module.finBasis ℚ W
  let q : Fin k → Fin 4 → ℚ := fun s j => bD₀_C.repr ⟨(vB s : Ω).1, hW (vB s).2⟩ j
  have hq_ind : LinearIndependent ℚ q := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum0 : ∑ s : Fin k, c s • vB s = 0 := by
      apply Subtype.ext; apply Subtype.ext
      have hrepr0 : bD₀_C.repr ⟨((∑ s : Fin k, c s • vB s : W) : Ω).1,
          hW (∑ s : Fin k, c s • vB s).2⟩ = 0 := by
        ext j
        have hlin : (⟨((∑ s : Fin k, c s • vB s : W) : Ω).1,
            hW (∑ s : Fin k, c s • vB s).2⟩ : cfg.D₀) =
            ∑ s : Fin k, c s • (⟨(vB s : Ω).1, hW (vB s).2⟩ : cfg.D₀) := by
          apply Subtype.ext; simp
        rw [hlin, map_sum]
        simpa [q, Finset.sum_apply, Rat.smul_def] using congrFun hc j
      have hd0 := bD₀_C.repr.injective (hrepr0.trans (map_zero bD₀_C.repr).symm)
      exact congrArg (fun x : cfg.D₀ => (x : ℂ)) hd0
    exact (Fintype.linearIndependent_iff.mp vB.linearIndependent) c hsum0
  have hv_sum : ∀ s : Fin k, ((vB s : Ω) : ℂ) = ∑ j : Fin 4, (q s j : ℂ) * cfg.y_C j := by
    intro s
    have h1 := congrArg (fun x : cfg.D₀ => (x : ℂ))
      (bD₀_C.sum_repr ⟨(vB s : Ω).1, hW (vB s).2⟩).symm
    rw [Submodule.coe_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    change q s j • (bD₀_C j : ℂ) = (q s j : ℂ) * cfg.y_C j
    rw [Rat.smul_def, hbD₀_C_apply j]
  have hT' : k = 3 → ∃ s, q s 0 ≠ 0 := by
    intro hk3
    by_contra hall
    push Not at hall
    let T_C : Submodule ℚ ℂ := Submodule.span ℚ (Set.range fun i : Fin 3 => cfg.y_C i.succ)
    have hWT : W_C ≤ T_C := by
      rintro _ ⟨w, hw, rfl⟩
      have hw_sum : (⟨w, hw⟩ : W) = ∑ s, vB.repr ⟨w, hw⟩ s • vB s := (vB.sum_repr _).symm
      have hwC : emb w = ∑ s, vB.repr ⟨w, hw⟩ s • ((vB s : Ω) : ℂ) := by
        have h1 := congrArg (fun u : W => ((u : Ω) : ℂ)) hw_sum
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
        change ((w : Ω) : ℂ) = _
        rw [h1]
        change cfg.Ω_sub.val (∑ s, vB.repr ⟨w, hw⟩ s • (vB s : Ω)) = _
        rw [map_sum]
        rfl
      rw [hwC]
      refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
      rw [hv_sum s, Fin.sum_univ_four, hall s, Rat.cast_zero, zero_mul, zero_add]
      refine T_C.add_mem (T_C.add_mem ?_ ?_) ?_
      · exact T_C.smul_of_tower_mem (q s 1) (Submodule.subset_span ⟨0, rfl⟩) |>
          fun h => by simpa [Rat.smul_def] using h
      · exact T_C.smul_of_tower_mem (q s 2) (Submodule.subset_span ⟨1, rfl⟩) |>
          fun h => by simpa [Rat.smul_def] using h
      · exact T_C.smul_of_tower_mem (q s 3) (Submodule.subset_span ⟨2, rfl⟩) |>
          fun h => by simpa [Rat.smul_def] using h
    have : FiniteDimensional ℚ T_C := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
    have hT_fin : Module.finrank ℚ T_C = 3 := by
      have hli : LinearIndependent ℚ (fun i : Fin 3 => cfg.y_C i.succ) :=
        cfg.hy_ind.comp _ (Fin.succ_injective _)
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hWT_eq : W_C = T_C :=
      Submodule.eq_of_le_of_finrank_eq hWT (by rw [hWC_fin, hT_fin]; exact hk3)
    apply hy_notin
    rw [hWT_eq]
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj₀
    exact Submodule.subset_span ⟨i, rfl⟩
  let m : ℕ := ∏ s : Fin k, ∏ j : Fin 4, (q s j).den
  have hm_pos : 0 < m :=
    Finset.prod_pos fun s _ => Finset.prod_pos fun j _ => (q s j).pos
  have hex_a : ∀ s j, ∃ z : ℤ, (z : ℚ) = (m : ℚ) * q s j := by
    intro s j
    have hdvd : (q s j).den ∣ m :=
      dvd_trans (Finset.dvd_prod_of_mem (fun j' => (q s j').den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun s' => ∏ j' : Fin 4, (q s' j').den) (Finset.mem_univ s))
    rcases hdvd with ⟨c, hc⟩
    refine ⟨(c : ℤ) * (q s j).num, ?_⟩
    rw [hc]
    have hqj := Rat.mul_den_eq_num (q s j)
    push_cast
    linear_combination (c : ℚ) * hqj.symm
  choose a ha using hex_a
  let αB : B := ⟨⟨cfg.αC, cfg.hB₀_le cfg.hα_B₀⟩, cfg.hα_B₀⟩
  have hαB : ∀ c : ℚ, (c : B) ≠ αB := by
    intro c h
    apply cfg.hα_irr c
    have h1 := congrArg (fun x : B => ((x : Ω) : ℂ)) h
    rw [← map_ratCast (cfg.Ω_sub.val.toRingHom.comp cfg.B₀_in_Ω.val.toRingHom) c]
    exact h1
  have hαB_ne : αB ≠ 0 := by
    intro h0
    apply cfg.hα_ne
    exact congrArg (fun x : B => ((x : Ω) : ℂ)) h0
  have hNB_ne : (N : B) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  let c : Fin k → B := fun s => αB ^ (a s 1) * (N : B) ^ (a s 3)
  have hc : ∀ s, c s ≠ 0 := fun s =>
    mul_ne_zero (zpow_ne_zero _ hαB_ne) (zpow_ne_zero _ hNB_ne)
  have hc_val : ∀ s, (((c s : B) : Ω) : ℂ) = cfg.αC ^ (a s 1) * (N : ℂ) ^ (a s 3) := by
    intro s
    let f : B →+* ℂ := cfg.Ω_sub.val.toRingHom.comp cfg.B₀_in_Ω.val.toRingHom
    change f (αB ^ (a s 1) * (N : B) ^ (a s 3)) = _
    rw [map_mul, map_zpow₀, map_zpow₀, map_intCast]
    rfl
  let L_W : IntermediateField B Ω :=
    IntermediateField.adjoin B (PiTower.FrozenRound4.expGraphSet cfg.E₀_in_Ω W hW)
  have hy_vals : cfg.y_C 0 = cfg.gen 1 ∧ cfg.y_C 1 = cfg.gen 0 ∧
      cfg.y_C 2 = cfg.αC * cfg.gen 0 ∧ cfg.y_C 3 = cfg.gen 2 * cfg.gen 0 := by
    rw [cfg.hy_eq]
    exact ⟨rfl, rfl, rfl, rfl⟩
  refine rat_trdeg_of_lift hαB hk q hq_ind hT' m hm_pos a ha c hc φ L_W ?_ ?_
  · intro s
    have hEq : φ ((a s 0 : FractionRing (MvPolynomial (Fin 4) B)) *
            algebraMap (MvPolynomial (Fin 4) B) (FractionRing (MvPolynomial (Fin 4) B)) (MvPolynomial.X 1) +
         (a s 1 : FractionRing (MvPolynomial (Fin 4) B)) *
            algebraMap (MvPolynomial (Fin 4) B) (FractionRing (MvPolynomial (Fin 4) B)) (MvPolynomial.X 0) +
         (a s 2 : FractionRing (MvPolynomial (Fin 4) B)) *
            algebraMap B (FractionRing (MvPolynomial (Fin 4) B)) αB *
            algebraMap (MvPolynomial (Fin 4) B) (FractionRing (MvPolynomial (Fin 4) B)) (MvPolynomial.X 0) +
         (a s 3 : FractionRing (MvPolynomial (Fin 4) B)) *
            algebraMap (MvPolynomial (Fin 4) B) (FractionRing (MvPolynomial (Fin 4) B)) (MvPolynomial.X 2) *
            algebraMap (MvPolynomial (Fin 4) B) (FractionRing (MvPolynomial (Fin 4) B)) (MvPolynomial.X 0)) =
        (m : Ω) * (vB s : Ω) := by
      apply Subtype.ext
      change cfg.Ω_sub.val (φ _) = cfg.Ω_sub.val ((m : Ω) * (vB s : Ω))
      simp only [map_add, map_mul, map_intCast, map_natCast, hφ_X, AlgHom.commutes]
      change (a s 0 : ℂ) * cfg.gen 1 + (a s 1 : ℂ) * cfg.gen 0 + (a s 2 : ℂ) * cfg.αC * cfg.gen 0 +
        (a s 3 : ℂ) * cfg.gen 2 * cfg.gen 0 = (m : ℂ) * ((vB s : Ω) : ℂ)
      rw [hv_sum, Fin.sum_univ_four]
      have haC : ∀ j : Fin 4, (a s j : ℂ) = (m : ℂ) * (q s j : ℂ) := by
        intro j; exact_mod_cast ha s j
      rcases hy_vals with ⟨hy0, hy1, hy2, hy3⟩
      rw [hy0, hy1, hy2, hy3, haC 0, haC 1, haC 2, haC 3]
      ring
    rw [hEq]
    exact L_W.mul_mem (L_W.natCast_mem m)
      (IntermediateField.subset_adjoin B _ (Or.inl (vB s).2))
  · intro s
    have hEq : φ (algebraMap B (FractionRing (MvPolynomial (Fin 4) B)) (c s) *
         (algebraMap (MvPolynomial (Fin 4) B) (FractionRing (MvPolynomial (Fin 4) B))
            (MvPolynomial.X 2)) ^ (a s 2)) =
        ((cfg.E₀_in_Ω ⟨(vB s : Ω), hW (vB s).2⟩ : Ωˣ) : Ω) ^ m := by
      apply Subtype.ext
      have hE_eq : (((cfg.E₀_in_Ω ⟨(vB s : Ω), hW (vB s).2⟩ : Ωˣ) : Ω) : ℂ) ^ m =
          cfg.αC ^ (a s 1) * cfg.gen 2 ^ (a s 2) * (N : ℂ) ^ (a s 3) := by
        have hv_sum' : (⟨(vB s : Ω).1, hW (vB s).2⟩ : cfg.D₀) =
            ∑ j : Fin 4, q s j • bD₀_C j := (bD₀_C.sum_repr _).symm
        have hE_zsmul : ∀ (u : cfg.D₀) (z : ℤ), cfg.E₀ (z • u) = cfg.E₀ u ^ z := by
          intro u z
          have hnat : ∀ n : ℕ, cfg.E₀ (n • u) = cfg.E₀ u ^ n := by
            intro n; induction n with
            | zero => simp [cfg.hE₀_zero]
            | succ n ih => rw [succ_nsmul, cfg.hE₀_add, ih, pow_succ]
          have hneg : ∀ v : cfg.D₀, cfg.E₀ (-v) = (cfg.E₀ v)⁻¹ := by
            intro v
            apply eq_inv_of_mul_eq_one_left
            rw [← cfg.hE₀_add, neg_add_cancel, cfg.hE₀_zero]
          cases z with
          | ofNat n => simpa [Int.ofNat_eq_natCast, zpow_natCast] using hnat n
          | negSucc n =>
            rw [negSucc_zsmul, hneg, hnat (n + 1), zpow_negSucc]
        have hE_nsmul : ∀ (u : cfg.D₀) (n : ℕ), cfg.E₀ (n • u) = cfg.E₀ u ^ n := by
          intro u n; simpa using hE_zsmul u (n : ℤ)
        have hmd : m • (⟨(vB s : Ω).1, hW (vB s).2⟩ : cfg.D₀) =
            ∑ j : Fin 4, a s j • bD₀_C j := by
          rw [hv_sum', Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Int.cast_smul_eq_zsmul ℚ (a s j), ha s j, ← Nat.cast_smul_eq_nsmul ℚ m,
            smul_smul]
        have hE_sum : ∀ S : Finset (Fin 4), ∀ f : Fin 4 → cfg.D₀,
            cfg.E₀ (∑ j ∈ S, f j) = ∏ j ∈ S, cfg.E₀ (f j) := by
          intro S f
          induction S using Finset.induction with
          | empty => simp [cfg.hE₀_zero]
          | insert j S hj ih =>
            rw [Finset.sum_insert hj, cfg.hE₀_add, Finset.prod_insert hj, ih]
        have hunit_eq : cfg.E₀ ⟨(vB s : Ω).1, hW (vB s).2⟩ ^ m =
            ∏ j : Fin 4, cfg.E₀ (bD₀_C j) ^ (a s j) := by
          rw [← hE_nsmul, hmd, hE_sum]
          exact Finset.prod_congr rfl fun j _ => hE_zsmul (bD₀_C j) (a s j)
        have hC_eq := congrArg (fun u : ℂˣ => (u : ℂ)) hunit_eq
        have hb_val : ∀ j : Fin 4, ((cfg.E₀ (bD₀_C j) : ℂˣ) : ℂ) =
            ![1, cfg.αC, cfg.gen 2, (N : ℂ)] j := by
          intro j
          have hEqj : bD₀_C j = ⟨cfg.y_C j, cfg.y_mem j⟩ := by
            apply Subtype.ext; exact hbD₀_C_apply j
          rw [hEqj]
          exact cfg.hE₀_y j
        simp only [Fin.prod_univ_four, Units.val_pow_eq_pow_val, Units.val_mul,
          Units.val_zpow_eq_zpow_val, hb_val] at hC_eq
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_zpow, one_mul] at hC_eq
        have hval : (((cfg.E₀_in_Ω ⟨(vB s : Ω), hW (vB s).2⟩ : Ωˣ) : Ω) : ℂ) =
            ((cfg.E₀ ⟨(vB s : Ω).1, hW (vB s).2⟩ : ℂˣ) : ℂ) := rfl
        rw [hval, hC_eq]
      have hφ_G : (φ (algebraMap B (FractionRing (MvPolynomial (Fin 4) B)) (c s) *
         (algebraMap (MvPolynomial (Fin 4) B) (FractionRing (MvPolynomial (Fin 4) B))
            (MvPolynomial.X 2)) ^ (a s 2)) : ℂ) =
          cfg.αC ^ (a s 1) * (N : ℂ) ^ (a s 3) * cfg.gen 2 ^ (a s 2) := by
        change cfg.Ω_sub.val (φ _) = _
        simp only [map_mul, map_zpow₀, AlgHom.commutes, hφ_X]
        rw [← hc_val s]
        rfl
      change (φ _ : ℂ) = cfg.Ω_sub.val (((cfg.E₀_in_Ω ⟨(vB s : Ω), hW (vB s).2⟩ : Ωˣ) : Ω) ^ m)
      rw [hφ_G, map_pow cfg.Ω_sub.val]
      change _ = (((cfg.E₀_in_Ω ⟨(vB s : Ω), hW (vB s).2⟩ : Ωˣ) : Ω) : ℂ) ^ m
      rw [hE_eq]
      ring
    rw [hEq]
    exact L_W.pow_mem (IntermediateField.subset_adjoin B _ (Or.inr ⟨vB s, rfl⟩)) m

/-- Package an `AlgBase3Config` as a `PartialExpSubfield` seeding the free ELA-closure chain. -/
noncomputable def toPartialExpSubfield (cfg : AlgBase3Config p N) : PartialExpSubfield where
  F := cfg.Ω_sub
  hF_count := cfg.hΩ_count
  hF_algCl := cfg.hΩ_algCl
  D := cfg.D₀
  hD_le := cfg.hD₀_le
  E := cfg.E₀
  hE_zero := cfg.hE₀_zero
  hE_add := cfg.hE₀_add
  hE_mem := cfg.hE₀_mem
  hE_roots := cfg.hE₀_roots

end AlgBase3Config

/-- **Lock-1 Algebraic-Base Height-3 Barrier (General Prime `p ∤ N`):**
For every prime `p` and integer `N ≥ 2` with `¬ p ∣ N.toNat`, there exists a countable
algebraically closed characteristic-zero exponential field `(K, E)` with cyclic kernel `τ ℤ`,
algebraic irrational `α` (`α ^ 2 = p`), transcendental `γ`, and algebraic third super-root
`E ℓ = α`, `E (α * ℓ) = γ`, `E (γ * ℓ) = N` satisfying:
- Waldschmidt–Roy `SatisfiesStrongFourExpFull K E` & `SatisfiesStrongFourExp K E`;
- `SatisfiesFourExp`, `SatisfiesFiveExp`, `SatisfiesSixExp`, `SatisfiesLWOverQBar`,
  `SatisfiesLW`, `SatisfiesAIL`;
- `SatisfiesSchanuelDefect K E 1` (and `¬ SatisfiesSchanuelDefect K E 0`);
- Zero-defect `n`-tuple Schanuel over `ℚ` for all `n ≤ 2`! -/
theorem lock1_algBase_height3_barrier_prime (p : ℕ) (hp : Nat.Prime p) (N : ℤ) (hN : 2 ≤ N)
    (hndvd : ¬ p ∣ N.toNat) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ ℓ α γ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      Transcendental ℚ τ ∧ α ^ (2 : ℕ) = (p : K) ∧
      IsAlgebraic ℚ α ∧ ¬ (∃ q : ℚ, (q : K) = α) ∧ Transcendental ℚ γ ∧
      ((E ℓ : Kˣ) : K) = α ∧ ((E (α * ℓ) : Kˣ) : K) = γ ∧ ((E (γ * ℓ) : Kˣ) : K) = (N : K) ∧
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
  classical
  let cfg := buildAlgBase3Config p hp N hN hndvd
  let P₀ := cfg.toPartialExpSubfield
  let K_sub := elaField P₀
  let K := ↥K_sub
  have : IsAlgClosed K := isAlgClosed_elaField P₀
  have : Countable K := countable_elaField P₀
  let E : K → Kˣ := elaExp P₀
  have h0 : E 0 = 1 := elaExp_zero P₀
  have hadd : ∀ a b : K, E (a + b) = E a * E b := elaExp_add P₀
  have hsurj : Function.Surjective E := elaExp_surjective P₀
  have hΩ_le_K : cfg.Ω_sub ≤ K_sub := elaChain_F_le_elaField P₀ 0
  let τ : K := ⟨cfg.gen 1, hΩ_le_K (cfg.hgen_mem 1)⟩
  let ℓ : K := ⟨cfg.gen 0, hΩ_le_K (cfg.hgen_mem 0)⟩
  let γ : K := ⟨cfg.gen 2, hΩ_le_K (cfg.hgen_mem 2)⟩
  let α : K := ⟨cfg.αC, hΩ_le_K (cfg.hB₀_le cfg.hα_B₀)⟩
  let tK : Fin 3 → K := ![ℓ, α * ℓ, γ * ℓ]
  let T : Submodule ℚ K := Submodule.span ℚ (Set.range tK)
  let t : Fin 3 → T := fun j => ⟨tK j, Submodule.subset_span ⟨j, rfl⟩⟩
  let emb : K →ₗ[ℚ] ℂ := Submodule.subtype K_sub.toSubmodule
  have hemb_inj : Function.Injective emb := Subtype.val_injective
  have htK_C : ∀ j : Fin 3, ((tK j : K) : ℂ) = cfg.y_C j.succ := by
    intro j
    fin_cases j <;> simp [tK, ℓ, α, γ, cfg.hy_eq] <;> rfl
  have hy_stage : ∀ j : Fin 4, cfg.y_C j ∈ (elaChain P₀ 0).D := fun j => cfg.y_mem j
  have hyK : ∀ j : Fin 4, cfg.y_C j ∈ K_sub := fun j =>
    hΩ_le_K (cfg.hD₀_le _ (cfg.y_mem j))
  have hE_y : ∀ j : Fin 4,
      ((E ⟨cfg.y_C j, hyK j⟩ : Kˣ) : ℂ) = ![1, cfg.αC, cfg.gen 2, (N : ℂ)] j := by
    intro j
    change ((elaExpC P₀ ⟨cfg.y_C j, hyK j⟩ : ℂˣ) : ℂ) = _
    rw [elaExpC_eq_stage P₀ _ 0 (hy_stage j)]
    exact cfg.hE₀_y j
  have hy_vals : cfg.y_C 0 = cfg.gen 1 ∧ cfg.y_C 1 = cfg.gen 0 ∧
      cfg.y_C 2 = cfg.αC * cfg.gen 0 ∧ cfg.y_C 3 = cfg.gen 2 * cfg.gen 0 := by
    rw [cfg.hy_eq]
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hy0, hy1, hy2, hy3⟩ := hy_vals
  have hτ : Transcendental ℚ τ := by
    intro halg
    apply cfg.hgen_ind.transcendental 1
    rcases halg with ⟨q, hq, hqeval⟩
    refine ⟨q.map (algebraMap ℚ ↥cfg.B₀), Polynomial.map_ne_zero hq, ?_⟩
    have hcomp : Polynomial.aeval (cfg.gen 1) (q.map (algebraMap ℚ ↥cfg.B₀)) =
        ((Polynomial.aeval τ q : K) : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
      exact (Polynomial.hom_eval₂ q (algebraMap ℚ K) K_sub.val.toRingHom τ).symm
    rw [hcomp, hqeval]; rfl
  have hα_sq : α ^ (2 : ℕ) = (p : K) := by
    apply Subtype.ext
    change K_sub.val (α ^ (2 : ℕ)) = K_sub.val (p : K)
    rw [map_pow, map_natCast]
    exact cfg.hα_sq
  have hα_alg : IsAlgebraic ℚ α :=
    IsAlgebraic.of_pow (n := 2) two_pos (by rw [hα_sq]; exact isAlgebraic_natCast p)
  have hα_irr : ¬ (∃ q : ℚ, (q : K) = α) := by
    rintro ⟨q, hq⟩
    apply cfg.hα_irr q
    have h1 := congrArg (fun z : K => (z : ℂ)) hq
    rw [← map_ratCast K_sub.val q]
    exact h1
  have hγ : Transcendental ℚ γ := by
    intro halg
    apply cfg.hgen_ind.transcendental 2
    rcases halg with ⟨q, hq, hqeval⟩
    refine ⟨q.map (algebraMap ℚ ↥cfg.B₀), Polynomial.map_ne_zero hq, ?_⟩
    have hcomp : Polynomial.aeval (cfg.gen 2) (q.map (algebraMap ℚ ↥cfg.B₀)) =
        ((Polynomial.aeval γ q : K) : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
      exact (Polynomial.hom_eval₂ q (algebraMap ℚ K) K_sub.val.toRingHom γ).symm
    rw [hcomp, hqeval]; rfl
  have hEℓ : ((E ℓ : Kˣ) : K) = α := by
    apply Subtype.ext
    have hℓ : ℓ = ⟨cfg.y_C 1, hyK 1⟩ := Subtype.ext hy1.symm
    rw [hℓ, hE_y 1]
    rfl
  have hEαℓ : ((E (α * ℓ) : Kˣ) : K) = γ := by
    apply Subtype.ext
    have hαℓ : α * ℓ = ⟨cfg.y_C 2, hyK 2⟩ := by
      apply Subtype.ext; change K_sub.val (α * ℓ) = _; rw [map_mul]; exact hy2.symm
    rw [hαℓ, hE_y 2]
    rfl
  have hEγℓ : ((E (γ * ℓ) : Kˣ) : K) = (N : K) := by
    apply Subtype.ext
    have hγℓ : γ * ℓ = ⟨cfg.y_C 3, hyK 3⟩ := by
      apply Subtype.ext; change K_sub.val (γ * ℓ) = _; rw [map_mul]; exact hy3.symm
    rw [hγℓ, hE_y 3]
    change _ = K_sub.val (N : K)
    rw [map_intCast]
    rfl
  have hker : ∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ := by
    intro z
    rw [elaExp_ker P₀ z]
    constructor
    · rintro ⟨hzD₀, hE0⟩
      rcases (cfg.hE₀_ker ⟨z.1, hzD₀⟩).mp hE0 with ⟨k, hk⟩
      refine ⟨k, Subtype.ext ?_⟩
      change (z : ℂ) = K_sub.val ((k : K) * τ)
      simp only [map_mul, map_intCast]
      exact hk
    · rintro ⟨k, hk⟩
      have hkC : (z : ℂ) = (k : ℂ) * cfg.gen 1 := by
        have h1 : (z : ℂ) = K_sub.val ((k : K) * τ) := congrArg (fun w : K => (w : ℂ)) hk
        simp only [map_mul, map_intCast] at h1
        exact h1
      have hzD₀ : z.1 ∈ cfg.D₀ := by
        have hmem : (k : ℚ) • cfg.y_C 0 ∈ cfg.D₀ := cfg.D₀.smul_mem _ (cfg.y_mem 0)
        have hEq : (k : ℚ) • cfg.y_C 0 = (z : ℂ) := by
          rw [hkC, Rat.smul_def, hy0]
          push_cast; ring
        exact hEq ▸ hmem
      exact ⟨hzD₀, (cfg.hE₀_ker ⟨z.1, hzD₀⟩).mpr ⟨k, hkC⟩⟩
  have htK_li : LinearIndependent ℚ tK := by
    have hC : LinearIndependent ℚ (fun j : Fin 3 => cfg.y_C j.succ) :=
      cfg.hy_ind.comp _ (Fin.succ_injective _)
    apply LinearIndependent.of_comp emb
    convert hC using 1
    funext j
    exact htK_C j
  have hli : LinearIndependent ℚ t := LinearIndependent.of_comp T.subtype htK_li
  have hspan : T = Submodule.span ℚ (Set.range fun j : Fin 3 => (t j : K)) := rfl
  have hpred : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ T ≤ V →
      PiTower.FrozenRound4.ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top := by
    intro V hV_fd hnot_T
    unfold PiTower.FrozenRound4.ZilberPredimNonnegOverQBar
    rw [trdeg_adjoin_algCl_eq, ← Module.finrank_eq_rank ℚ V]
    let V_C : Submodule ℚ ℂ := V.map emb
    have hV_fin_eq : Module.finrank ℚ V_C = Module.finrank ℚ V :=
      (Submodule.equivMapOfInjective emb hemb_inj V).finrank_eq.symm
    have hV_C_fd : FiniteDimensional ℚ V_C :=
      (Submodule.equivMapOfInjective emb hemb_inj V).finiteDimensional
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
    let W_Ω : Submodule ℚ ↥cfg.Ω_sub := W_C.comap (Submodule.subtype cfg.Ω_sub.toSubmodule)
    have hW_le : W_Ω ≤ cfg.D₀_in_Ω := fun _ hx => hx.2
    have hW_T : ∃ j : Fin 4, j ≠ 0 ∧ ∀ w ∈ W_Ω, (w : ℂ) ≠ cfg.y_C j := by
      by_contra hcon
      push Not at hcon
      apply hnot_T
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨w, hw, hwe⟩ := hcon i.succ (Fin.succ_ne_zero i)
      rcases hw.1 with ⟨v, hvV, hvw⟩
      have hv_eq : v = tK i := by
        apply Subtype.ext
        rw [htK_C i]
        exact hvw.trans hwe
      exact hv_eq ▸ hvV
    have hT1b := cfg.predim_of_not_T hN W_Ω hW_le hW_T
    unfold PiTower.FrozenRound4.ZilberPredimNonnegOverQBar at hT1b
    rw [trdeg_adjoin_algCl_eq] at hT1b
    let eW : W_Ω ≃ₗ[ℚ] W_C :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, cfg.hD₀_le x.1 x.2.2⟩, x.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hW_C_fd : FiniteDimensional ℚ W_C := Submodule.finiteDimensional_of_le inf_le_left
    have hW_Ω_fd : FiniteDimensional ℚ W_Ω := eW.symm.finiteDimensional
    have hW_fin_eq : Module.finrank ℚ W_Ω = Module.finrank ℚ W_C := eW.finrank_eq
    let L₀_C : IntermediateField ℚ ℂ :=
      IntermediateField.adjoin ℚ (expGraphSetC P₀ W_C inf_le_right)
    let L₀_Ω : IntermediateField ℚ ↥cfg.Ω_sub :=
      IntermediateField.adjoin ℚ (PiTower.FrozenRound4.expGraphSet cfg.E₀_in_Ω W_Ω hW_le)
    have htr_L0 : Algebra.trdeg ℚ ↥L₀_Ω ≤ Algebra.trdeg ℚ ↥L₀_C := by
      have hmap_le : L₀_Ω.map cfg.Ω_sub.val ≤ L₀_C := by
        rintro _ ⟨u, hu, rfl⟩
        have hsub : L₀_Ω ≤ L₀_C.comap cfg.Ω_sub.val := by
          rw [IntermediateField.adjoin_le_iff]
          rintro z (hz | ⟨x, rfl⟩)
          · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hz)
          · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨⟨x.1.1, x.2⟩, rfl⟩)
        exact hsub hu
      let ψ : ↥L₀_Ω →ₐ[ℚ] ↥L₀_C :=
        (IntermediateField.inclusion hmap_le).comp (L₀_Ω.equivMap cfg.Ω_sub.val).toAlgHom
      exact trdeg_le_of_injective ψ
        ((IntermediateField.inclusion_injective hmap_le).comp
          (L₀_Ω.equivMap cfg.Ω_sub.val).injective)
    have hW_C_le_trL0 : (Module.finrank ℚ W_C : Cardinal) ≤ Algebra.trdeg ℚ ↥L₀_C := by
      rw [← hW_fin_eq, Module.finrank_eq_rank ℚ W_Ω]
      exact hT1b.trans htr_L0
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
      IntermediateField.adjoin ℚ (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V le_top)
    have htr_LV : Algebra.trdeg ℚ ↥L_V_C ≤ Algebra.trdeg ℚ ↥L_V_K := by
      have hsub : L_V_C ≤ L_V_K.map K_sub.val := by
        rw [IntermediateField.adjoin_le_iff]
        rintro w (⟨v, hvV, rfl⟩ | ⟨⟨w', ⟨v, hvV, hvw⟩⟩, rfl⟩)
        · exact ⟨v, IntermediateField.subset_adjoin ℚ _ (Or.inl hvV), rfl⟩
        · refine ⟨((E v : Kˣ) : K),
            IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨⟨v, hvV⟩, rfl⟩), ?_⟩
          change ((elaExpC P₀ v : ℂˣ) : ℂ) = _
          have hvM : v.1 ∈ (elaChain P₀ M).D := hVM ⟨v, hvV, rfl⟩
          rw [elaExpC_eq_stage P₀ v M hvM]
          congr 2
          exact Subtype.ext hvw
      let ψ : ↥L_V_C →ₐ[ℚ] ↥L_V_K :=
        (L_V_K.equivMap K_sub.val).symm.toAlgHom.comp (IntermediateField.inclusion hsub)
      exact trdeg_le_of_injective ψ
        ((L_V_K.equivMap K_sub.val).symm.injective.comp
          (IntermediateField.inclusion_injective hsub))
    calc (Module.finrank ℚ V : Cardinal)
        = (Module.finrank ℚ V_C : Cardinal) := by rw [hV_fin_eq]
      _ ≤ Algebra.trdeg ↥P₀.F (IntermediateField.adjoin ↥P₀.F S_V_C) +
            (Module.finrank ℚ W_C : Cardinal) := hS3
      _ ≤ Algebra.trdeg ↥P₀.F (IntermediateField.adjoin ↥P₀.F S_V_C) +
            Algebra.trdeg ℚ ↥L₀_C := by gcongr
      _ = Algebra.trdeg ℚ ↥L₀_C +
            Algebra.trdeg ↥P₀.F (IntermediateField.adjoin ↥P₀.F S_V_C) := add_comm _ _
      _ ≤ Algebra.trdeg ℚ ↥L_V_C := hadd_base
      _ ≤ Algebra.trdeg ℚ ↥L_V_K := htr_LV
  -- Derive the entire abstract transcendence & defect-1 suite from `hpred`!
  have hrank : Module.finrank ℚ T = 3 := finrank_span_eq_of_linearIndependent_subtype hli hspan
  have : FiniteDimensional ℚ T := Module.finite_of_finrank_pos (by omega)
  have hUp2 : SatisfiesSchanuelPredimUpTo K E 2 :=
    satisfiesSchanuelPredimUpTo_of_predim_avoiding_subspace E T (by omega) hpred
  have hT_ne : T ≠ ⊥ := ne_bot_of_linearIndependent_subtype hli
  have hS1 : SatisfiesSchanuelDefectSubspace K E 1 :=
    satisfiesSchanuelDefectSubspace_one_of_predim_avoiding E T hT_ne hpred
  have hT1 : SatisfiesSchanuelDefect K E 1 :=
    satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd hS1
  let g : Fin 2 → K := ![ℓ, γ]
  let G : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g)
  have hℓG : ℓ ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hγG : γ ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hmemAlg : ∀ z ∈ G, IsAlgebraic ↥G z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨z, hz⟩
  have hαG : IsAlgebraic ↥G α := hα_alg.tower_top ↥G
  have halg_t : ∀ x ∈ Set.range tK ∪ Set.range (fun i => ((E (tK i) : Kˣ) : K)),
      IsAlgebraic ↥G x := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · fin_cases j
      · exact hmemAlg _ hℓG
      · exact hαG.mul (hmemAlg _ hℓG)
      · exact hmemAlg _ (G.mul_mem hγG hℓG)
    · fin_cases j
      · change IsAlgebraic ↥G ((E ℓ : Kˣ) : K); rw [hEℓ]; exact hαG
      · change IsAlgebraic ↥G ((E (α * ℓ) : Kˣ) : K); rw [hEαℓ]; exact hmemAlg _ hγG
      · change IsAlgebraic ↥G ((E (γ * ℓ) : Kˣ) : K); rw [hEγℓ]; exact hmemAlg _ (G.intCast_mem N)
  have hT0 : ¬ SatisfiesSchanuelDefect K E 0 :=
    not_satisfiesSchanuelDefect_of_isAlgebraic E 0 tK htK_li g halg_t (by norm_num)
  have hℓ0 : ℓ ≠ 0 := by
    intro hℓ_eq
    rw [hℓ_eq, h0, Units.val_one] at hEℓ
    exact hα_irr ⟨1, by simpa using hEℓ⟩
  have hanchor : ∃ d₁ ∈ T, Transcendental ℚ d₁ := by
    by_cases hℓ_alg : IsAlgebraic ℚ ℓ
    · exact ⟨t 2, (t 2).2, by
        change Transcendental ℚ (γ * ℓ)
        rw [mul_comm]
        exact transcendental_mul_of_isAlgebraic hℓ_alg hℓ0 hγ⟩
    · exact ⟨t 0, (t 0).2, hℓ_alg⟩
  have hLWQ : SatisfiesLWOverQBar K E :=
    satisfiesLWOverQBar_of_predim_avoiding_subspace E h0 hadd T hanchor hpred
  have hAIL : SatisfiesAIL K E :=
    satisfiesAIL_of_predim_avoiding_subspace E h0 hadd T
      ⟨t 1, (t 1).2, by change Transcendental ℚ ((E (α * ℓ) : Kˣ) : K); rw [hEαℓ]; exact hγ⟩ hpred
  obtain ⟨-, -, -, -, h4, h5, h6⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  have hS4F : SatisfiesStrongFourExpFull K E := strongFourExpFull_of_ail h0 hadd hAIL
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, E, τ, ℓ, α, γ,
    h0, hadd, hsurj, hτ, hα_sq, hα_alg, hα_irr, hγ, hEℓ, hEαℓ, hEγℓ, hker,
    hS4F, satisfiesStrongFourExp_of_full hS4F, h4, h5, h6, hLWQ,
    satisfiesLW_of_satisfiesLWOverQBar hLWQ, hAIL, hT1, hT0,
    schanuelTuple_of_predimUpTo h0 hadd hUp2⟩

/-- **Uniform Lock-1 Algebraic-Base Height-3 Barrier (`O2` across all `N ≥ 2`):**
For EVERY integer `N ≥ 2`, there exists a countable algebraically closed char-0 exponential field
`(K, E)` with cyclic kernel `τ ℤ` containing an algebraic irrational third super-root `α` of `N`
(`E ℓ = α`, `E (α * ℓ) = γ`, `E (γ * ℓ) = N`) while satisfying `Strong4EFull + Strong4E + 4E + 5E +
6E + LW + AIL + Defect-1 Schanuel` and zero-defect `n`-tuple Schanuel over `ℚ` for all `n ≤ 2`. -/
theorem lock1_superRoot3_transcendence_barrier_uniform (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ ℓ α γ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      Transcendental ℚ τ ∧ IsAlgebraic ℚ α ∧ ¬ (∃ q : ℚ, (q : K) = α) ∧ Transcendental ℚ γ ∧
      ((E ℓ : Kˣ) : K) = α ∧ ((E (α * ℓ) : Kˣ) : K) = γ ∧ ((E (γ * ℓ) : Kˣ) : K) = (N : K) ∧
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
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (N.toNat + 1)
  have hndvd : ¬ p ∣ N.toNat := by
    intro hdvd
    have hle := Nat.le_of_dvd (by omega : 0 < N.toNat) hdvd
    omega
  obtain ⟨K, i1, i2, i3, i4, E, τ, ℓ, α, γ, h0, hadd, hsurj, hτ, _, hα_alg, hα_irr, hγ, hEℓ,
    hEαℓ, hEγℓ, hker, hS4F, hS4, h4, h5, h6, hLWQ, hLW, hAIL, hT1, hT0, hUp2⟩ :=
    lock1_algBase_height3_barrier_prime p hp_prime N hN hndvd
  exact ⟨K, i1, i2, i3, i4, E, τ, ℓ, α, γ, h0, hadd, hsurj, hτ, hα_alg, hα_irr, hγ, hEℓ, hEαℓ,
    hEγℓ, hker, hS4F, hS4, h4, h5, h6, hLWQ, hLW, hAIL, hT1, hT0, hUp2⟩

/-- **Lock-1 Barrier for `Transcendental ℚ (superRoot3 2)` (`N = 2`, `α ^ 2 = 3`):**
There exists a countable algebraically closed char-0 exponential field `(K, E)` with cyclic kernel
`τ ℤ` in which `α` (`α ^ 2 = 3`, algebraic irrational!) is a third super-root of `2`
(`E ℓ = α`, `E (α * ℓ) = γ` transcendental, `E (γ * ℓ) = 2`), while `(K, E)` satisfies
`Strong4EFull + Strong4E + 4E + 5E + 6E + LW + AIL + Defect-1 Schanuel` AND zero-defect `n`-tuple
Schanuel over `ℚ` for all `n ≤ 2`. -/
theorem lock1_superRoot3_transcendence_barrier :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ ℓ α γ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      Transcendental ℚ τ ∧ α ^ (2 : ℕ) = (3 : K) ∧
      IsAlgebraic ℚ α ∧ ¬ (∃ q : ℚ, (q : K) = α) ∧ Transcendental ℚ γ ∧
      ((E ℓ : Kˣ) : K) = α ∧ ((E (α * ℓ) : Kˣ) : K) = γ ∧ ((E (γ * ℓ) : Kˣ) : K) = (2 : K) ∧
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
  simpa using lock1_algBase_height3_barrier_prime 3 (by decide) 2 le_rfl (by decide)

/-- **Bonus `O3` Obstruction (`α = √2` fails at `N = 2` both abstractly and over `ℝ`):**
1. In ANY characteristic-zero exponential field `(K, E)` with `E (a + b) = E a * E b` and kernel
   `ker E = τ ℤ`, if `E ℓ = α` with `α ^ 2 = 2` and `E (γ * ℓ) = 2`, then
   `E (2 * ℓ) = α ^ 2 = 2 = E (γ * ℓ)`, forcing `(γ - 2) * ℓ ∈ τ ℤ` and `ℚ`-linear dependence of
   `![τ, ℓ, γ * ℓ]`. (This explains why `p ∤ N`, e.g. `α ^ 2 = 3`, is strictly necessary!)
2. Over `(ℝ, exp)`, `^3 (√2) < 2`, hence `^3 (√2) ≠ 2` and `√2 < superRoot3 2` unconditionally. -/
theorem o3_sqrt2_cannot_be_third_superroot_of_two_with_std_exp_power :
    (∀ (K : Type) [Field K] [CharZero K] (E : K → Kˣ) (τ ℓ α γ : K),
      E 0 = 1 → (∀ a b : K, E (a + b) = E a * E b) →
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) →
      ((E ℓ : Kˣ) : K) = α → α ^ (2 : ℕ) = 2 → ((E (γ * ℓ) : Kˣ) : K) = 2 →
      (∃ k : ℤ, (γ - 2) * ℓ = (k : K) * τ) ∧ ¬ LinearIndependent ℚ ![τ, ℓ, γ * ℓ]) ∧
    (PiTower.tetration (Real.sqrt 2) 3 < 2 ∧ PiTower.tetration (Real.sqrt 2) 3 ≠ 2 ∧
      Real.sqrt 2 < superRoot3 2) := by
  constructor
  · intro K _ _ E τ ℓ α γ h0 hadd hker hEℓ hα2 hEγℓ
    have hE2ℓ : ((E (2 * ℓ) : Kˣ) : K) = 2 := by
      have h2 : (2 : K) * ℓ = ℓ + ℓ := by ring
      rw [h2, hadd, Units.val_mul, hEℓ, ← sq, hα2]
    have hunit_eq : E (γ * ℓ) = E (2 * ℓ) := by
      apply Units.ext
      rw [hEγℓ, hE2ℓ]
    have hEsub : E ((γ - 2) * ℓ) = 1 := by
      have hdiff : (γ - 2) * ℓ = γ * ℓ + -(2 * ℓ) := by ring
      rw [hdiff, hadd, PiTower.BarrierModelsSatisfyAil.E_neg h0 hadd, hunit_eq, mul_inv_cancel]
    obtain ⟨k, hk⟩ := (hker ((γ - 2) * ℓ)).mp hEsub
    refine ⟨⟨k, hk⟩, ?_⟩
    intro hli
    have hzero := (Fintype.linearIndependent_iff.mp hli) ![(k : ℚ), 2, -1] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Rat.smul_def, Rat.cast_intCast, Rat.cast_ofNat,
        Rat.cast_neg, Rat.cast_one]
      linear_combination -hk) 2
    norm_num at hzero
  · have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt_lt2 : Real.sqrt 2 < 2 := by
      have hsq : Real.sqrt 2 ^ (2 : ℕ) = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have hsq_rpow : (Real.sqrt 2) ^ (2 : ℝ) = 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt (by norm_num)]
    have htet2_lt2 : (Real.sqrt 2) ^ (Real.sqrt 2) < 2 := by
      calc (Real.sqrt 2) ^ (Real.sqrt 2)
          < (Real.sqrt 2) ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hsqrt_gt1 hsqrt_lt2
        _ = 2 := hsq_rpow
    have htet3_lt2 : PiTower.tetration (Real.sqrt 2) 3 < 2 := by
      rw [PiTower.tetration_three]
      calc (Real.sqrt 2) ^ ((Real.sqrt 2) ^ (Real.sqrt 2))
          < (Real.sqrt 2) ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hsqrt_gt1 htet2_lt2
        _ = 2 := hsq_rpow
    exact ⟨htet3_lt2, htet3_lt2.ne,
      (lt_superRoot3_iff (by norm_num) hsqrt_gt1.le).mpr htet3_lt2⟩

end S4_Lock1AlgBaseHeight3Barrier

/-! ## Section 5: Mandatory `O3` Hypothesis-Necessity Witnesses -/

section S5_O3Witnesses

/-- **`O3` Witness 1 (`N = 16 = 2 ^ (2 ^ 2)`):**
`superRoot3 16 = 2`, so `¬ Irrational (superRoot3 16)` and BOTH `superRoot3 16 = 2` and
`^2 (superRoot3 16) = 4` are algebraic over `ℚ`. This proves that `¬ ∃ m ≥ 2, m ^ (m ^ m) = N`
is strictly necessary in `irrational_superRoot3` and `superRoot3_transcendental_dichotomy`. -/
theorem o3_superRoot3_sixteen_eq_two :
    superRoot3 16 = 2 ∧
    ¬ Irrational (superRoot3 16) ∧
    IsAlgebraic ℚ (superRoot3 16) ∧
    IsAlgebraic ℚ (PiTower.tetration (superRoot3 16) 2) := by
  have h22 : PiTower.tetration (2 : ℝ) 2 = 4 := by
    rw [PiTower.tetration_two, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h23 : PiTower.tetration (2 : ℝ) 3 = 16 := by
    rw [PiTower.tetration_succ, h22, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hs16 : superRoot3 16 = 2 :=
    (superRoot3_unique (by norm_num) (by norm_num) h23).symm
  refine ⟨hs16, ?_, ?_, ?_⟩
  · rw [hs16]
    intro hirr
    exact hirr ⟨2, by norm_num⟩
  · rw [hs16]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))
  · rw [hs16, h22]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (4 : ℚ))

/-- **`O3` Witness 2 (`N = 65536 = ^4 2`):**
`superRoot4 65536 = 2`, `^2 (superRoot4 65536) = 4`, and `^3 (superRoot4 65536) = 16` are all
rational integers, falsifying all three disjuncts of `superRoot4_transcendental_trichotomy`.
This proves `¬ ∃ m ≥ 2, PiTower.tetration m 4 = N` is strictly necessary. -/
theorem o3_superRoot4_65536_eq_two :
    superRoot4 65536 = 2 ∧
    PiTower.tetration (superRoot4 65536) 2 = 4 ∧
    PiTower.tetration (superRoot4 65536) 3 = 16 ∧
    ¬ (Transcendental ℚ (superRoot4 65536) ∨
        Transcendental ℚ (PiTower.tetration (superRoot4 65536) 2) ∨
        Transcendental ℚ (PiTower.tetration (superRoot4 65536) 3)) := by
  have ht65536 : superRoot4 65536 = 2 :=
    (superRoot4_unique (by norm_num) (by norm_num) tetration_two_four_eq).symm
  have h22 : PiTower.tetration (superRoot4 65536) 2 = 4 := by
    rw [ht65536, PiTower.tetration_two, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h23 : PiTower.tetration (superRoot4 65536) 3 = 16 := by
    rw [PiTower.tetration_succ, h22, ht65536, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  refine ⟨ht65536, h22, h23, ?_⟩
  rintro (h1 | h2 | h3)
  · rw [ht65536] at h1
    exact h1 (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))
  · rw [h22] at h2
    exact h2 (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (4 : ℚ)))
  · rw [h23] at h3
    exact h3 (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (16 : ℚ)))

end S5_O3Witnesses

end PiTower.MoonshotSuperRootDichotomyAndBounds
