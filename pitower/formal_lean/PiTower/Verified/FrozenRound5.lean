/-
# PiTower Round 5: Frozen Target & Pre-Registration Statements (O1)

Imports Mathlib modules ONLY. Holds `def T_<id> : Prop` for Round 5 formal targets (both
canonical Round 5 deliverables frozen post-proof and pre-registered Wave-11 / Breakthrough
open targets frozen prior to prover dispatch) plus `def W_<id>_<tag> : Prop` for Round 5
O3 hypothesis-necessity witnesses.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Finset.Interval

namespace PiTower.FrozenRound5

/-! ## Shared Inlined Definitions -/

/-- Right-associative real tetration. -/
noncomputable def tetration (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | h + 1 => x ^ tetration x h

/-- The 5 coupled complex logarithms `(i π, log t, t log t, t^t log t, (t^(t^t)) log t)`. -/
noncomputable def coupledTowerLogs (t : ℝ) : Fin 5 → ℂ :=
  ![Complex.I * (Real.pi : ℂ),
    ((Real.log t : ℝ) : ℂ),
    ((t * Real.log t : ℝ) : ℂ),
    (((t ^ t) * Real.log t : ℝ) : ℂ),
    (((t ^ (t ^ t)) * Real.log t : ℝ) : ℂ)]

/-! ## Canonical Round 5 Targets & Flagships (Proved & Post-Proof Frozen) -/

/-- **R5.1b (Silver — Unconditional Coupled Rank-4 `(i π + Tower)` Logarithm Independence).** -/
def T_R5_1b : Prop :=
  4 ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range (coupledTowerLogs Real.pi)))

/-- **R5.3a (Gold — Hadamard's Determinant Inequality over `ℂ` & Constant-Free Hanson `lcm[1..n] ≤ 3^n`).** -/
def T_R5_3a : Prop :=
  (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ),
    ‖A.det‖ ^ 2 ≤ ∏ i : Fin m, ∑ j : Fin m, ‖A i j‖ ^ 2) ∧
  (∀ n : ℕ, (Finset.Icc 1 n).lcm id ≤ 3 ^ n)

/-- **R5.szzb_86 (Gold — `WeakPNT` `SZZB(2,1,2)` Sub-`8.6` Irrationality Measure for `π`).** -/
def T_R5_szzb_86 : Prop :=
  ¬ LiouvilleWith ((86 : ℝ) / 10) Real.pi

/-- **R5.pi_trdeg2_six (Gold — Unconditional Pure-`π` Tower Algebraic Independence on `Icc 1 6`).** -/
def T_R5_pi_trdeg2_six : Prop :=
  ∃ k ∈ Finset.Icc 1 6, AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ k)]

/-- **R5.coupled_trdeg2 (Gold — Coupled `(3 × 2, T > 0)` `π`-Tower Algebraic Independence up to `π^(π³)`).** -/
def T_R5_coupled_trdeg2 : Prop :=
  ∃ u ∈ ({Real.log Real.pi, Real.pi ^ Real.pi, Real.pi ^ (Real.pi ^ 2),
      Real.pi ^ (Real.pi ^ 3)} : Finset ℝ),
    AlgebraicIndependent ℚ ![Real.pi, u]

/-- **R5.euler_gs_family (Silver — Uniform `O2` Euler–Gelfond–Schneider `exp(π β)` Family).** -/
def T_R5_euler_gs_family : Prop :=
  ∀ (β : ℂ), IsAlgebraic ℚ β → (¬ ∃ q : ℚ, β = (q : ℂ) * Complex.I) →
    Transcendental ℚ (Complex.exp ((Real.pi : ℂ) * β))

/-- **R5.koebe_mu (Gold — CDT §4 Rank-2 Koebe `a = i` PNT-Free `< 564/25` & Unit-`τ` `(7542/500, 7543/500)` Enclosures).** -/
def T_R5_koebe_mu : Prop :=
  let L := Real.log (4 + 2 * Real.sqrt 2)
  let α := 2 * Real.log (Real.sqrt (4 + 2 * Real.sqrt 2) + Real.sqrt 2 + 1)
  ((1 / 2 : ℝ) / (1 - Real.sqrt (1 - (L / 2 - (3 / 4 : ℝ) * Real.log ((149 : ℝ) / 50)) / α)) <
      (564 : ℝ) / 25) ∧
    ((7542 : ℝ) / 500 < (1 / 2 : ℝ) / (1 - Real.sqrt (1 - (L / 2 - (3 / 4 : ℝ)) / α))) ∧
    ((1 / 2 : ℝ) / (1 - Real.sqrt (1 - (L / 2 - (3 / 4 : ℝ)) / α)) < (7543 : ℝ) / 500)

/-! ## Pre-Registered Open Wave-11 & Breakthrough Targets (Frozen Prior to Prover Dispatch!) -/

/-- **R5.pi_trdeg2_five (Gold, Pre-Registered Open — Geometric-Grid `T = 0` Pure-`π` Tightening `Icc 1 5`).** -/
def T_R5_pi_trdeg2_five : Prop :=
  ∃ k ∈ Finset.Icc 1 5, AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ k)]

/-- **R5.euler_geometric_trdeg2 (Gold, Pre-Registered Open — Euler–Geometric `exp(i π^k)` Algebraic Independence).** -/
def T_R5_euler_geometric_trdeg2 : Prop :=
  ∃ k ∈ Finset.Icc 2 6,
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp (Complex.I * (Real.pi : ℂ) ^ k)]

/-- **R5.gelfond_quartic (Gold, Pre-Registered Open — Gel'fond 1949 Quartic Case `d = 4` Pair Independence).** -/
def T_R5_gelfond_quartic : Prop :=
  ∃ u ∈ ({(2 : ℝ) ^ ((2 : ℝ) ^ ((1 : ℝ) / 4)), (2 : ℝ) ^ Real.sqrt 2,
      (2 : ℝ) ^ ((2 : ℝ) ^ ((3 : ℝ) / 4))} : Finset ℝ),
    ∃ v ∈ ({(2 : ℝ) ^ ((2 : ℝ) ^ ((1 : ℝ) / 4)), (2 : ℝ) ^ Real.sqrt 2,
        (2 : ℝ) ^ ((2 : ℝ) ^ ((3 : ℝ) / 4))} : Finset ℝ),
      AlgebraicIndependent ℚ ![u, v]

/-- **R5.pnt_free_pi_lt_107_div_10 (Gold, Pre-Registered Open — PNT-Free `SZZB` `¬ LiouvilleWith (107/10) π`).** -/
def T_R5_pnt_free_pi_lt_107_div_10 : Prop :=
  ¬ LiouvilleWith ((107 : ℝ) / 10) Real.pi

/-- **R5.pi_mu_lt_8 (Gold, Pre-Registered Open — Tier-2a `ZZ(2,2,3)` `¬ LiouvilleWith 8 π`).** -/
def T_R5_pi_mu_lt_8 : Prop :=
  ¬ LiouvilleWith (8 : ℝ) Real.pi

/-- **R5.pi_mu_lt_711_div_100 (Gold, Pre-Registered Open — Zeilberger–Zudilin `ZZ(2,2,3)` `¬ LiouvilleWith (711/100) π`).** -/
def T_R5_pi_mu_lt_711_div_100 : Prop :=
  ¬ LiouvilleWith ((711 : ℝ) / 100) Real.pi

/-- **R5.five_exponentials (Gold, Pre-Registered Open — Unconditional Five Exponentials Theorem).** -/
def T_R5_five_exponentials : Prop :=
  ∀ x₁ x₂ y₁ y₂ γ : ℂ,
    LinearIndependent ℚ ![x₁, x₂] → LinearIndependent ℚ ![y₁, y₂] →
    IsAlgebraic ℚ γ → γ ≠ 0 →
    Transcendental ℚ (Complex.exp (x₁ * y₁)) ∨
      Transcendental ℚ (Complex.exp (x₁ * y₂)) ∨
      Transcendental ℚ (Complex.exp (x₂ * y₁)) ∨
      Transcendental ℚ (Complex.exp (x₂ * y₂)) ∨
      Transcendental ℚ (Complex.exp (γ * x₂ / x₁))

/-- **R5.4a–d (Breakthrough, Pre-Registered Open — Primary Rational & `π`-Tower Non-Integrality Targets).** -/
def T_R5_4a : Prop :=
  ∀ r : ℚ, 0 < r → (∃ N : ℤ, tetration (r : ℝ) 4 = (N : ℝ)) → ∃ m : ℤ, r = (m : ℚ)

def T_R5_4b : Prop :=
  ¬ ∃ N : ℤ, tetration ((22 : ℝ) / 7) 4 = (N : ℝ)

def T_R5_4c : Prop :=
  Irrational (Real.pi ^ Real.pi) ∨ Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))

def T_R5_4d : Prop :=
  ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)

/-! ## Round 5 O3 Hypothesis-Necessity Witness Specifications -/

/-- R5.1b: dropping non-integrality of the base (`t = 2`) collapses the 5-element coupled log span to `finrank < 4`. -/
def W_R5_1b_nonint_needed : Prop :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range (coupledTowerLogs 2))) < 4

/-- R5.3a: replacing base `3` by base `2` in `lcm[1..n] ≤ B^n` fails at `n = 5` (`lcm[1..5] = 60 > 32`). -/
def W_R5_3a_two_pow_fails : Prop :=
  ¬ (∀ n : ℕ, (Finset.Icc 1 n).lcm id ≤ 2 ^ n)

/-- R5.euler_gs_family: dropping `β ∉ iℚ` (`β = i / 3`) yields algebraic `exp(π i / 3)`. -/
def W_R5_euler_gs_imag_rat_needed : Prop :=
  IsAlgebraic ℚ (Complex.I / 3) ∧
    (∃ q : ℚ, Complex.I / 3 = (q : ℂ) * Complex.I) ∧
    IsAlgebraic ℚ (Complex.exp ((Real.pi : ℂ) * (Complex.I / 3)))

/-- R5.koebe_mu: at `a = -1` (`log 2`, `n_root = 2`, `L = log 4`), the rank-2 Koebe holonomy slope `L / 2 - 3 / 4` is strictly negative. -/
def W_R5_koebe_neg_one_slope_neg : Prop :=
  Real.log 4 / 2 - (3 / 4 : ℝ) < 0

end PiTower.FrozenRound5
