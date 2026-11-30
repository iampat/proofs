import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import PiTower.Verified.AsymmetricGelfondAndBarrierLw
import PiTower.Verified.BarrierModelsSatisfyAil
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.Defs
import PiTower.Verified.ExponentialFieldBarrier
import PiTower.Verified.FrozenRound4
import PiTower.Verified.FrozenRound4Check
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.MoonshotRationalTowerGaloisAndBounds
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds
import PiTower.Verified.MoonshotTrillionDenomAndSuperExpRationals
import PiTower.Verified.ObstructionTheory
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.RationalTowers
import PiTower.Verified.SchneiderEngine
import PiTower.Verified.SiegelAndSubharmonicBounds
import PiTower.Verified.SixExponentials
import PiTower.Verified.TijdemanZeroEstimate

/-!
# Round 8 Wave 4 (`w4_b2_t2_duality_and_barriers`): Self-Tower Duality, 2-Value & 6-Value Transcendence Collapses on `log 2 / log r`, and Exact Lock-1 Rank-3 Minimality for `t_2`

Track B (`t2_irrational`), Niche `N5_hybrid_transcendence`.

## Summary of Formalized Results (`PiTower.Staging.W4B2T2Duality`)

1. **Exact Self-Tower Duality & Unconditional Gelfond-Schneider Transcendence of `(^3 r)^(^3 r)` under `^4 r = 2` (Section 1):**
   - `tet4_eq_two_implies_two_rpow_rpow_eq_tet3_rpow_tet3`: for every real `r > 1`,
     `PiTower.tetration r 4 = 2 → (2 : ℝ) ^ (r ^ r) = (PiTower.tetration r 3) ^ (PiTower.tetration r 3)`.
   - `tet4_eq_two_implies_two_rpow_tet3_eq_rpow_sq` and `tet4_eq_two_implies_two_rpow_tet3_zpow`:
     under `PiTower.tetration r 4 = 2`, `(2 : ℝ) ^ (PiTower.tetration r 3) = r ^ ((PiTower.tetration r 3) ^ 2)`
     and `∀ k : ℤ, (2 : ℝ) ^ ((PiTower.tetration r 3) ^ k) = r ^ ((PiTower.tetration r 3) ^ (k + 1))`.
   - `transcendental_two_rpow_rat_rpow_self` and `tet4_eq_two_implies_transcendental_tet3_rpow_tet3`:
     for every positive non-integer rational `r`, `r ^ r` is algebraic irrational of degree `d ≥ 2`
     dividing `r.den`, so `(2 : ℝ) ^ (r ^ r)` is unconditionally transcendental by Gelfond-Schneider;
     hence for `1 < r`, `r.den ≠ 1`, `PiTower.tetration (r : ℝ) 4 = 2` forces
     `Transcendental ℚ ((PiTower.tetration (r : ℝ) 3) ^ (PiTower.tetration (r : ℝ) 3))` unconditionally.

2. **Unconditional 2-Value Six-Exponentials & 6-Value Pure `trdeg ≥ 2` Collapses on `θ = log 2 / log r` (Section 2):**
   - `exists_transcendental_two_rpow_logRatio_pair`: applying Six Exponentials to
     `{log r, log 2} × {1, θ, θ^2}` (`θ := log 2 / log r`), the six exponentials collapse to
     `{r, 2, 2^θ, 2^(θ^2)}`, proving `Transcendental ℚ ((2 : ℝ) ^ θ) ∨ Transcendental ℚ ((2 : ℝ) ^ (θ ^ 2))`
     unconditionally for every non-integer rational `r > 1` (and specializing to `^3 r` under `^4 r = 2`).
   - `two_le_trdeg_pure_two_rpow_logRatio_six`: applying the pure-exponential `5 × 4` Waldschmidt
     engine `gm_trdeg_two_five_four` to `{1, θ, θ^2, θ^3, θ^4} × {log r, log 2, θ log 2, θ^2 log 2}`,
     both `r ∈ ℚ` and `2 ∈ ℚ` drop out of `adjoin ℚ`, collapsing all 20 exponentials to the 6 pure
     values `{2^θ, 2^(θ^2), ..., 2^(θ^6)}` with `trdeg_ℚ ≥ 2` unconditionally (and specializing to
     `^3 r` under `^4 r = 2`).

3. **Exact Classical Conjecture Lock-1 Barrier for `t_2` (`n = 3` Minimality) (Section 3):**
   - `classical_conjectures_lock1_barrier_tet4_two_uniform` and
     `schanuel_rank_three_exact_minimality_for_t2`: packages in a single countable algebraically
     closed exponential field `(K, E)` that `ExpFieldSchanuelLe K E 2`,
     `SatisfiesStrongFourExpFull K E` (plus `4E`, `5E`, `6E`, `AIL`, `GS`, `Baker`, `HL`, `LW`),
     and `SatisfiesSchanuelDefectSubspace K E 1` are all consistent with `^4_E r = 2` for every
     non-integer rational `r > 1` (in particular every `r ∈ (1, 3/2)` and inside the two-trillion
     Farey window), whereas `ExpFieldSchanuelLe K E 3` (and `RealSchanuelAt` at rank `n = 3` on `ℝ`)
     refutes `^4 r = 2`.

4. **O3 Controls (Section 4):**
   - `o3_control_r_eq_two_collapses_rational`: verifies that at integer `r = 2` (`r.den = 1`),
     `θ = 1`, `2^θ = 2`, `2^(θ^2) = 2`, `2^(2^2) = 16`, and `trdeg = 0`, confirming `r.den ≠ 1` is
     strictly necessary.
   - `o3_control_superRoot4_two_self_tower_duality`: verifies that at the true real super-root
     `t_2 = superRoot4 2`, `^4 t_2 = 2` and `(2 : ℝ) ^ (t_2 ^ t_2) = (^3 t_2) ^ (^3 t_2)` hold
     unconditionally.
-/

namespace PiTower.Staging.W4B2T2Duality

open scoped Cardinal Polynomial
open IntermediateField
open PiTower.FrozenRound4
open PiTower.BarrierModelsSatisfyAil
open PiTower.AsymmetricGelfondAndBarrierLw
open PiTower.BarrierSchanuelDefectAndEulerGs
open PiTower.MoonshotFourExpAndTowerReductions
open PiTower.MoonshotSuperRootDichotomyAndBounds

/-! ## Section 1: Exact Self-Tower Duality under `^4 r = 2` & Unconditional Transcendence of `(^3 r)^(^3 r)` -/

/-- Logarithmic ratio `θ(r) = log 2 / log r` associated with a rational base `r`. -/
noncomputable def logRatio (r : ℚ) : ℝ :=
  Real.log 2 / Real.log (r : ℝ)

/-- A rational number `r` has denominator `≠ 1` if and only if it is not an integer. -/
theorem rat_den_ne_one_iff_not_int (r : ℚ) :
    r.den ≠ 1 ↔ ¬ ∃ m : ℤ, r = (m : ℚ) := by
  constructor
  · rintro hne ⟨m, rfl⟩
    exact hne (Rat.den_intCast m)
  · intro hno h1
    apply hno
    refine ⟨r.num, ?_⟩
    have hmul := Rat.mul_den_eq_num r
    rw [h1, Nat.cast_one, mul_one] at hmul
    exact hmul

/-- Every rational `r` strictly between `1` and `2` (in particular `r ∈ (1, 3/2)`) has `r.den ≠ 1`. -/
theorem rat_den_ne_one_of_one_lt_lt_two {r : ℚ} (h1 : 1 < r) (h2 : r < 2) : r.den ≠ 1 := by
  rw [rat_den_ne_one_iff_not_int]
  rintro ⟨m, rfl⟩
  have hm1 : (1 : ℤ) < m := by exact_mod_cast h1
  have hm2 : m < 2 := by exact_mod_cast h2
  omega

/-- Exact real equivalence on `(1, ∞)`: `^4 r = 2 ↔ ^3 r = log 2 / log r`. -/
theorem tet4_eq_two_iff_tet3_eq_log2_div_log {r : ℝ} (hr : 1 < r) :
    PiTower.tetration r 4 = 2 ↔ PiTower.tetration r 3 = Real.log 2 / Real.log r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr
  constructor
  · intro h4
    have hlog := congrArg Real.log h4
    rw [PiTower.tetration_exp_log hr0 3, Real.log_exp] at hlog
    exact (eq_div_iff hlogr_pos.ne').mpr hlog
  · intro hdiv
    have hmul : PiTower.tetration r 3 * Real.log r = Real.log 2 :=
      (eq_div_iff hlogr_pos.ne').mp hdiv
    rw [PiTower.tetration_exp_log hr0 3, hmul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- Rational-base specialization of `tet4_eq_two_iff_tet3_eq_log2_div_log` in terms of `logRatio r`. -/
theorem tet4_eq_two_iff_tet3_eq_logRatio {r : ℚ} (hr : 1 < r) :
    PiTower.tetration (r : ℝ) 4 = 2 ↔ PiTower.tetration (r : ℝ) 3 = logRatio r := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  exact tet4_eq_two_iff_tet3_eq_log2_div_log hrR

/-- **Goal 1A (`tet4_eq_two_implies_two_rpow_rpow_eq_tet3_rpow_tet3`):**
For every real `r > 1`, `PiTower.tetration r 4 = 2` implies the exact self-tower duality
`(2 : ℝ) ^ (r ^ r) = (PiTower.tetration r 3) ^ (PiTower.tetration r 3)`. -/
theorem tet4_eq_two_implies_two_rpow_rpow_eq_tet3_rpow_tet3 {r : ℝ} (hr : 1 < r)
    (h4 : PiTower.tetration r 4 = 2) :
    (2 : ℝ) ^ (r ^ r) = (PiTower.tetration r 3) ^ (PiTower.tetration r 3) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hstep : r ^ PiTower.tetration r 3 = 2 := by
    rwa [← PiTower.tetration_succ r 3]
  calc (2 : ℝ) ^ (r ^ r)
      = (r ^ PiTower.tetration r 3) ^ (r ^ r) := by rw [hstep]
    _ = r ^ (PiTower.tetration r 3 * (r ^ r)) := (Real.rpow_mul hr0.le _ _).symm
    _ = r ^ ((r ^ r) * PiTower.tetration r 3) := by rw [mul_comm]
    _ = (r ^ (r ^ r)) ^ PiTower.tetration r 3 := Real.rpow_mul hr0.le _ _
    _ = (PiTower.tetration r 3) ^ (PiTower.tetration r 3) := by rw [PiTower.tetration_three]

/-- **Goal 1B (Integer-Power Tower-Shift Identity under `^4 r = 2`):**
For every real `r > 1` with `PiTower.tetration r 4 = 2` and every `k : ℤ`,
`(2 : ℝ) ^ ((PiTower.tetration r 3) ^ k) = r ^ ((PiTower.tetration r 3) ^ (k + 1))`. -/
theorem tet4_eq_two_implies_two_rpow_tet3_zpow {r : ℝ} (hr : 1 < r)
    (h4 : PiTower.tetration r 4 = 2) :
    ∀ k : ℤ,
      (2 : ℝ) ^ ((PiTower.tetration r 3) ^ k) = r ^ ((PiTower.tetration r 3) ^ (k + 1)) := by
  intro k
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hu_pos : 0 < PiTower.tetration r 3 := PiTower.tetration_pos hr0 3
  have hstep : r ^ PiTower.tetration r 3 = 2 := by
    rwa [← PiTower.tetration_succ r 3]
  calc (2 : ℝ) ^ ((PiTower.tetration r 3) ^ k)
      = (r ^ PiTower.tetration r 3) ^ ((PiTower.tetration r 3) ^ k) := by rw [hstep]
    _ = r ^ (PiTower.tetration r 3 * (PiTower.tetration r 3) ^ k) :=
        (Real.rpow_mul hr0.le _ _).symm
    _ = r ^ ((PiTower.tetration r 3) ^ k * PiTower.tetration r 3) := by rw [mul_comm]
    _ = r ^ ((PiTower.tetration r 3) ^ (k + 1)) := by
        rw [← zpow_add_one₀ hu_pos.ne' k]

/-- Natural-exponent counterpart of `tet4_eq_two_implies_two_rpow_tet3_zpow`. -/
theorem tet4_eq_two_implies_two_rpow_tet3_pow {r : ℝ} (hr : 1 < r)
    (h4 : PiTower.tetration r 4 = 2) :
    ∀ k : ℕ,
      (2 : ℝ) ^ ((PiTower.tetration r 3) ^ k) = r ^ ((PiTower.tetration r 3) ^ (k + 1)) := by
  intro k
  have h := tet4_eq_two_implies_two_rpow_tet3_zpow hr h4 (k : ℤ)
  have hcast : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, zpow_natCast, zpow_natCast] at h
  exact h

/-- **Goal 1B (`k = 1` Quadratic Shift Identity under `^4 r = 2`):**
For every real `r > 1` with `PiTower.tetration r 4 = 2`,
`(2 : ℝ) ^ (PiTower.tetration r 3) = r ^ ((PiTower.tetration r 3) ^ 2)`. -/
theorem tet4_eq_two_implies_two_rpow_tet3_eq_rpow_sq {r : ℝ} (hr : 1 < r)
    (h4 : PiTower.tetration r 4 = 2) :
    (2 : ℝ) ^ (PiTower.tetration r 3) = r ^ ((PiTower.tetration r 3) ^ 2) := by
  simpa [pow_one] using tet4_eq_two_implies_two_rpow_tet3_pow hr h4 1

/-- For every positive non-integer rational `r`, `(r : ℝ) ^ (r : ℝ)` is algebraic irrational over `ℚ`
with minimal polynomial of degree `d ≥ 2`. -/
theorem rat_rpow_self_alg_irrational_deg_ge_two {r : ℚ} (hr : 0 < r) (hden : r.den ≠ 1) :
    Irrational ((r : ℝ) ^ (r : ℝ)) ∧
      IsAlgebraic ℚ ((r : ℝ) ^ (r : ℝ)) ∧
      2 ≤ (minpoly ℚ ((r : ℝ) ^ (r : ℝ))).natDegree := by
  have hnonint : ¬ ∃ m : ℤ, r = (m : ℚ) := (rat_den_ne_one_iff_not_int r).mp hden
  have hirr : Irrational ((r : ℝ) ^ (r : ℝ)) :=
    PiTower.GelfondSchneiderCorollaries.t1_1a r hr hnonint
  have halg : IsAlgebraic ℚ ((r : ℝ) ^ (r : ℝ)) :=
    PiTower.GelfondSchneiderCorollaries.isAlgebraic_rat_rpow_self hr
  have hd_pos : 0 < (minpoly ℚ ((r : ℝ) ^ (r : ℝ))).natDegree :=
    minpoly.natDegree_pos halg.isIntegral
  have hd_ne1 : (minpoly ℚ ((r : ℝ) ^ (r : ℝ))).natDegree ≠ 1 := by
    intro hd1
    have hmonic : (minpoly ℚ ((r : ℝ) ^ (r : ℝ))).Monic := minpoly.monic halg.isIntegral
    have hdeg1 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hd1)
    have hlc : (minpoly ℚ ((r : ℝ) ^ (r : ℝ))).coeff 1 = 1 := by
      rw [← hd1]; exact hmonic.leadingCoeff
    rw [hlc, map_one, one_mul] at hdeg1
    have haeval := minpoly.aeval ℚ ((r : ℝ) ^ (r : ℝ))
    rw [hdeg1, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haeval
    exact hirr ⟨-(minpoly ℚ ((r : ℝ) ^ (r : ℝ))).coeff 0, by
      push_cast
      change -(algebraMap ℚ ℝ ((minpoly ℚ ((r : ℝ) ^ (r : ℝ))).coeff 0)) = (r : ℝ) ^ (r : ℝ)
      linarith⟩
  exact ⟨hirr, halg, by omega⟩

/-- **Unconditional Gelfond-Schneider Transcendence of `2 ^ (r ^ r)`:**
For every positive rational `r` with `r.den ≠ 1`, `(2 : ℝ) ^ ((r : ℝ) ^ (r : ℝ))` is
unconditionally transcendental over `ℚ`. -/
theorem transcendental_two_rpow_rat_rpow_self {r : ℚ} (hr : 0 < r) (hden : r.den ≠ 1) :
    Transcendental ℚ ((2 : ℝ) ^ ((r : ℝ) ^ (r : ℝ))) := by
  obtain ⟨hirr, halg, _⟩ := rat_rpow_self_alg_irrational_deg_ge_two hr hden
  have h2_alg : IsAlgebraic ℚ (2 : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))
  exact PiTower.gelfond_schneider_real 2 ((r : ℝ) ^ (r : ℝ)) (by norm_num) (by norm_num)
    h2_alg halg hirr

/-- **Goal 1C (`tet4_eq_two_implies_transcendental_tet3_rpow_tet3`):**
For every rational `r > 1` with `r.den ≠ 1`, `PiTower.tetration (r : ℝ) 4 = 2` unconditionally
forces `(PiTower.tetration (r : ℝ) 3) ^ (PiTower.tetration (r : ℝ) 3)` (and equivalently
`logRatio r ^ logRatio r`) to be transcendental over `ℚ`. -/
theorem tet4_eq_two_implies_transcendental_tet3_rpow_tet3 {r : ℚ} (hr : 1 < r)
    (hden : r.den ≠ 1) (h4 : PiTower.tetration (r : ℝ) 4 = 2) :
    Transcendental ℚ ((PiTower.tetration (r : ℝ) 3) ^ (PiTower.tetration (r : ℝ) 3)) ∧
      Irrational ((PiTower.tetration (r : ℝ) 3) ^ (PiTower.tetration (r : ℝ) 3)) ∧
      Transcendental ℚ (logRatio r ^ logRatio r) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hdual := tet4_eq_two_implies_two_rpow_rpow_eq_tet3_rpow_tet3 hrR h4
  have htr2 := transcendental_two_rpow_rat_rpow_self (zero_lt_one.trans hr) hden
  have htr_tet3 :
      Transcendental ℚ ((PiTower.tetration (r : ℝ) 3) ^ (PiTower.tetration (r : ℝ) 3)) := by
    rwa [hdual] at htr2
  have htet3_eq : PiTower.tetration (r : ℝ) 3 = logRatio r :=
    (tet4_eq_two_iff_tet3_eq_logRatio hr).mp h4
  exact ⟨htr_tet3, htr_tet3.irrational, by rwa [htet3_eq] at htr_tet3⟩

/-! ## Section 2: Unconditional 2-Value Six-Exponentials & 6-Value Pure `trdeg ≥ 2` Collapses on `θ = log 2 / log r` -/

/-- Positivity of `logRatio r = log 2 / log r` for `r > 1`. -/
theorem logRatio_pos {r : ℚ} (hr : 1 < r) : 0 < logRatio r := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  exact div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (Real.log_pos hrR)

/-- Fundamental logarithm-scaling identity `logRatio r * log r = log 2` for `r > 1`. -/
theorem logRatio_mul_log {r : ℚ} (hr : 1 < r) :
    logRatio r * Real.log (r : ℝ) = Real.log 2 := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  unfold logRatio
  exact div_mul_cancel₀ (Real.log 2) (Real.log_pos hrR).ne'

/-- Defining base-change identity `(r : ℝ) ^ logRatio r = 2` for `r > 1`. -/
theorem rpow_logRatio_eq_two {r : ℚ} (hr : 1 < r) :
    (r : ℝ) ^ logRatio r = 2 := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  rw [Real.rpow_def_of_pos hr0, mul_comm, logRatio_mul_log hr,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- Unconditional shift identity `(2 : ℝ) ^ (logRatio r ^ k) = (r : ℝ) ^ (logRatio r ^ (k + 1))`
for every rational `r > 1` and every integer `k : ℤ` (independent of whether `^4 r = 2`). -/
theorem two_rpow_logRatio_zpow_eq_rat_rpow {r : ℚ} (hr : 1 < r) (k : ℤ) :
    (2 : ℝ) ^ (logRatio r ^ k) = (r : ℝ) ^ (logRatio r ^ (k + 1)) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hθ0 : logRatio r ≠ 0 := (logRatio_pos hr).ne'
  calc (2 : ℝ) ^ (logRatio r ^ k)
      = ((r : ℝ) ^ logRatio r) ^ (logRatio r ^ k) := by rw [rpow_logRatio_eq_two hr]
    _ = (r : ℝ) ^ (logRatio r * logRatio r ^ k) := (Real.rpow_mul hr0.le _ _).symm
    _ = (r : ℝ) ^ (logRatio r ^ k * logRatio r) := by rw [mul_comm]
    _ = (r : ℝ) ^ (logRatio r ^ (k + 1)) := by rw [← zpow_add_one₀ hθ0 k]

/-- Unconditional irrationality of `logRatio r = log 2 / log r` for every non-integer rational `r > 1`. -/
theorem irrational_logRatio {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    Irrational (logRatio r) := by
  rintro ⟨q, hq⟩
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hq_pos : 0 < q := by
    have hposR : 0 < (q : ℝ) := by rw [hq]; exact logRatio_pos hr
    exact_mod_cast hposR
  have hqnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hmul_log : (q.num.toNat : ℝ) * Real.log (r : ℝ) = (q.den : ℝ) * Real.log 2 := by
    have h1 : (q : ℝ) * Real.log (r : ℝ) = Real.log 2 := by
      rw [hq]; exact logRatio_mul_log hr
    have h2 : (q.den : ℝ) * (q : ℝ) = (q.num.toNat : ℝ) := by
      have h3 : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.den_mul_eq_num q
      have h4 : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hqnum_pos.le
      rw [h3]; exact_mod_cast h4.symm
    calc (q.num.toNat : ℝ) * Real.log (r : ℝ)
        = ((q.den : ℝ) * (q : ℝ)) * Real.log (r : ℝ) := by rw [h2]
      _ = (q.den : ℝ) * ((q : ℝ) * Real.log (r : ℝ)) := by ring
      _ = (q.den : ℝ) * Real.log 2 := by rw [h1]
  have hexp : (r : ℝ) ^ q.num.toNat = (2 : ℝ) ^ q.den := by
    have h := congrArg Real.exp hmul_log
    have hl : Real.exp ((q.num.toNat : ℝ) * Real.log (r : ℝ)) = (r : ℝ) ^ q.num.toNat := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr0, mul_comm]
    have hr' : Real.exp ((q.den : ℝ) * Real.log 2) = (2 : ℝ) ^ q.den := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rwa [hl, hr'] at h
  have hrat : r ^ q.num.toNat = (((2 ^ q.den : ℕ) : ℤ) : ℚ) := by
    have hR : ((r ^ q.num.toNat : ℚ) : ℝ) = ((((2 ^ q.den : ℕ) : ℤ) : ℚ) : ℝ) := by
      push_cast; exact hexp
    exact_mod_cast hR
  have hden_one : (r ^ q.num.toNat).den = 1 := by rw [hrat, Rat.den_intCast]
  rw [Rat.den_pow] at hden_one
  have hge2 : 2 ≤ r.den := by have := r.pos; omega
  have hnum_ne0 : q.num.toNat ≠ 0 := by omega
  have hpow_ge2 : 2 ≤ r.den ^ q.num.toNat := le_trans hge2 (Nat.le_self_pow hnum_ne0 _)
  omega

/-- Unconditional transcendence of `logRatio r = log 2 / log r` over `ℚ` for every non-integer
rational `r > 1` (by Gelfond-Schneider applied to `(r : ℝ) ^ logRatio r = 2`). -/
theorem transcendental_logRatio {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    Transcendental ℚ (logRatio r) := by
  intro halg
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hr_alg : IsAlgebraic ℚ (r : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) r)
  have hgs := PiTower.gelfond_schneider_real (r : ℝ) (logRatio r) hr0 hrR.ne'
    hr_alg halg (irrational_logRatio hr hden)
  rw [rpow_logRatio_eq_two hr] at hgs
  exact hgs (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))

/-- Complex lift of `transcendental_logRatio`. -/
theorem transcendental_logRatio_C {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    Transcendental ℚ ((logRatio r : ℝ) : ℂ) := by
  intro halg
  apply transcendental_logRatio hr hden
  rcases halg with ⟨p, hp, hpeval⟩
  refine ⟨p, hp, ?_⟩
  have hcomp : Polynomial.aeval ((logRatio r : ℝ) : ℂ) p =
      ((Polynomial.aeval (logRatio r) p : ℝ) : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) (logRatio r) p)
  rw [hcomp] at hpeval
  exact Complex.ofReal_eq_zero.mp hpeval

/-- Column pair `![log r, log 2]` in `ℂ` for Six Exponentials / Four Exponentials on `logRatio r`. -/
noncomputable def colLogRatTwo (r : ℚ) : Fin 2 → ℂ :=
  ![((Real.log (r : ℝ) : ℝ) : ℂ), ((Real.log 2 : ℝ) : ℂ)]

/-- Row triple `![1, θ, θ^2]` in `ℂ` (`θ = logRatio r`). -/
noncomputable def rowLogRatioSq (r : ℚ) : Fin 3 → ℂ :=
  ![(1 : ℂ), ((logRatio r : ℝ) : ℂ), ((logRatio r ^ (2 : ℕ) : ℝ) : ℂ)]

/-- Unconditional `ℚ`-linear independence of `![log r, log 2]` in `ℂ` for non-integer `r > 1`. -/
theorem linIndep_colLogRatTwo {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    LinearIndependent ℚ (colLogRatTwo r) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlogr_ne : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hrR).ne'
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsumC : (((g 0 : ℝ) * Real.log (r : ℝ) + (g 1 : ℝ) * Real.log 2 : ℝ) : ℂ) = 0 := by
    simpa [colLogRatTwo, Fin.sum_univ_two, Rat.smul_def] using hg
  have hsum : (g 0 : ℝ) * Real.log (r : ℝ) + (g 1 : ℝ) * Real.log 2 = 0 :=
    Complex.ofReal_eq_zero.mp hsumC
  have hg1 : g 1 = 0 := by
    by_contra h1
    apply irrational_logRatio hr hden
    refine ⟨-(g 0 / g 1), ?_⟩
    have h1R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
    unfold logRatio
    push_cast
    field_simp [h1R, hlogr_ne]
    linarith
  have hg0 : g 0 = 0 := by
    rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hsum
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hlogr_ne)
  intro i; fin_cases i
  · exact hg0
  · exact hg1

/-- Unconditional `ℚ`-linear independence of `![1, θ, θ^2]` in `ℂ` (`θ = logRatio r`). -/
theorem linIndep_rowLogRatioSq {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    LinearIndependent ℚ (rowLogRatioSq r) := by
  have h3 := PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
    (transcendental_logRatio_C hr hden) 3
  convert h3 using 1
  ext j
  fin_cases j
  · simp [rowLogRatioSq]
  · simp [rowLogRatioSq]
  · simp [rowLogRatioSq, Complex.ofReal_pow]

private theorem cexp_logTwo_mul_eq_two_rpow (t : ℝ) :
    Complex.exp (((Real.log 2 * t : ℝ) : ℂ)) = (((2 : ℝ) ^ t : ℝ) : ℂ) := by
  rw [← Complex.ofReal_exp, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem not_transcendental_ratCast_C (q : ℚ) : ¬ Transcendental ℚ (q : ℂ) := by
  intro htr
  exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q))

/-- **Goal 2A (`exists_transcendental_two_rpow_logRatio_pair`):**
Evaluating `SixExponentials` on `{log r, log 2} × {1, θ, θ^2}` (`θ := logRatio r = log 2 / log r`),
the entries `(0, 0) ↦ r`, `(0, 1) ↦ 2`, and `(1, 0) ↦ 2` are rational, while `(0, 2)` and `(1, 1)`
both equal `2 ^ θ` and `(1, 2)` equals `2 ^ (θ ^ 2)`. Hence for every non-integer rational `r > 1`,
at least one of `(2 : ℝ) ^ θ` and `(2 : ℝ) ^ (θ ^ 2)` is unconditionally transcendental over `ℚ`. -/
theorem exists_transcendental_two_rpow_logRatio_pair {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    Transcendental ℚ ((2 : ℝ) ^ logRatio r) ∨
      Transcendental ℚ ((2 : ℝ) ^ (logRatio r ^ 2)) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hmul := logRatio_mul_log hr
  obtain ⟨i, j, htrans⟩ := PiTower.SixExponentials.t1_4a (colLogRatTwo r) (rowLogRatioSq r)
    (linIndep_colLogRatTwo hr hden) (linIndep_rowLogRatioSq hr hden)
  fin_cases i <;> fin_cases j
  · -- `(0, 0)`: `exp (log r * 1) = r ∈ ℚ`
    exfalso
    change Transcendental ℚ (Complex.exp (colLogRatTwo r 0 * rowLogRatioSq r 0)) at htrans
    have hval : Complex.exp (colLogRatTwo r 0 * rowLogRatioSq r 0) = (r : ℂ) := by
      simp only [colLogRatTwo, rowLogRatioSq, Matrix.cons_val_zero, mul_one,
        ← Complex.ofReal_exp, Real.exp_log hr0]
      norm_cast
    rw [hval] at htrans
    exact not_transcendental_ratCast_C r htrans
  · -- `(0, 1)`: `exp (log r * θ) = 2 ∈ ℚ`
    exfalso
    change Transcendental ℚ (Complex.exp (colLogRatTwo r 0 * rowLogRatioSq r 1)) at htrans
    have hval : Complex.exp (colLogRatTwo r 0 * rowLogRatioSq r 1) = ((2 : ℚ) : ℂ) := by
      have harg : colLogRatTwo r 0 * rowLogRatioSq r 1 = ((Real.log 2 : ℝ) : ℂ) := by
        simp only [colLogRatTwo, rowLogRatioSq, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← Complex.ofReal_mul, mul_comm, hmul]
      rw [harg, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hval] at htrans
    exact not_transcendental_ratCast_C 2 htrans
  · -- `(0, 2)`: `exp (log r * θ^2) = 2 ^ θ`
    left
    change Transcendental ℚ (Complex.exp (colLogRatTwo r 0 * rowLogRatioSq r 2)) at htrans
    have harg : colLogRatTwo r 0 * rowLogRatioSq r 2 =
        ((Real.log 2 * logRatio r : ℝ) : ℂ) := by
      simp only [colLogRatTwo, rowLogRatioSq, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [← Complex.ofReal_mul]
      congr 1
      calc Real.log (r : ℝ) * logRatio r ^ 2
          = (logRatio r * Real.log (r : ℝ)) * logRatio r := by ring
        _ = Real.log 2 * logRatio r := by rw [hmul]
    rw [harg, cexp_logTwo_mul_eq_two_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `(1, 0)`: `exp (log 2 * 1) = 2 ∈ ℚ`
    exfalso
    change Transcendental ℚ (Complex.exp (colLogRatTwo r 1 * rowLogRatioSq r 0)) at htrans
    have hval : Complex.exp (colLogRatTwo r 1 * rowLogRatioSq r 0) = ((2 : ℚ) : ℂ) := by
      simp only [colLogRatTwo, rowLogRatioSq, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
        ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hval] at htrans
    exact not_transcendental_ratCast_C 2 htrans
  · -- `(1, 1)`: `exp (log 2 * θ) = 2 ^ θ`
    left
    change Transcendental ℚ (Complex.exp (colLogRatTwo r 1 * rowLogRatioSq r 1)) at htrans
    have harg : colLogRatTwo r 1 * rowLogRatioSq r 1 =
        ((Real.log 2 * logRatio r : ℝ) : ℂ) := by
      change ((Real.log 2 : ℝ) : ℂ) * ((logRatio r : ℝ) : ℂ) = _
      rw [← Complex.ofReal_mul]
    rw [harg, cexp_logTwo_mul_eq_two_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `(1, 2)`: `exp (log 2 * θ^2) = 2 ^ (θ ^ 2)`
    right
    change Transcendental ℚ (Complex.exp (colLogRatTwo r 1 * rowLogRatioSq r 2)) at htrans
    have harg : colLogRatTwo r 1 * rowLogRatioSq r 2 =
        ((Real.log 2 * (logRatio r ^ 2) : ℝ) : ℂ) := by
      change ((Real.log 2 : ℝ) : ℂ) * ((logRatio r ^ 2 : ℝ) : ℂ) = _
      rw [← Complex.ofReal_mul]
    rw [harg, cexp_logTwo_mul_eq_two_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans

/-- Irrationality corollary of `exists_transcendental_two_rpow_logRatio_pair`. -/
theorem exists_irrational_two_rpow_logRatio_pair {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    Irrational ((2 : ℝ) ^ logRatio r) ∨ Irrational ((2 : ℝ) ^ (logRatio r ^ 2)) := by
  rcases exists_transcendental_two_rpow_logRatio_pair hr hden with h | h
  · exact Or.inl h.irrational
  · exact Or.inr h.irrational

/-- **Goal 2A Specialization under `^4 r = 2` (`tet4_eq_two_implies_transcendental_two_rpow_tet3_pair`):**
For every non-integer rational `r > 1` with `PiTower.tetration (r : ℝ) 4 = 2`, at least one of
`(2 : ℝ) ^ (PiTower.tetration (r : ℝ) 3)` and `(2 : ℝ) ^ ((PiTower.tetration (r : ℝ) 3) ^ 2)`
(equivalently `(r : ℝ) ^ ((^3 r) ^ 2)` or `(r : ℝ) ^ ((^3 r) ^ 3)`) is transcendental over `ℚ`. -/
theorem tet4_eq_two_implies_transcendental_two_rpow_tet3_pair {r : ℚ} (hr : 1 < r)
    (hden : r.den ≠ 1) (h4 : PiTower.tetration (r : ℝ) 4 = 2) :
    (Transcendental ℚ ((2 : ℝ) ^ PiTower.tetration (r : ℝ) 3) ∨
      Transcendental ℚ ((2 : ℝ) ^ (PiTower.tetration (r : ℝ) 3 ^ 2))) ∧
    (Transcendental ℚ ((r : ℝ) ^ (PiTower.tetration (r : ℝ) 3 ^ 2)) ∨
      Transcendental ℚ ((r : ℝ) ^ (PiTower.tetration (r : ℝ) 3 ^ 3))) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have htet3 : PiTower.tetration (r : ℝ) 3 = logRatio r :=
    (tet4_eq_two_iff_tet3_eq_logRatio hr).mp h4
  have hpair : Transcendental ℚ ((2 : ℝ) ^ PiTower.tetration (r : ℝ) 3) ∨
      Transcendental ℚ ((2 : ℝ) ^ (PiTower.tetration (r : ℝ) 3 ^ 2)) := by
    rw [htet3]
    exact exists_transcendental_two_rpow_logRatio_pair hr hden
  have h1 := tet4_eq_two_implies_two_rpow_tet3_eq_rpow_sq hrR h4
  have h2 := tet4_eq_two_implies_two_rpow_tet3_pow hrR h4 2
  refine ⟨hpair, ?_⟩
  rcases hpair with ha | hb
  · exact Or.inl (h1 ▸ ha)
  · exact Or.inr (h2 ▸ hb)

/-- Conditional 1-value collapse under `PiTower.FourExponentialsConjecture` on `{log r, log 2} × {1, θ}`:
since `r, 2, 2 ∈ ℚ`, `(2 : ℝ) ^ logRatio r` itself is transcendental over `ℚ`. -/
theorem fourExp_implies_transcendental_two_rpow_logRatio
    (h4E : PiTower.FourExponentialsConjecture) {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    Transcendental ℚ ((2 : ℝ) ^ logRatio r) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hmul := logRatio_mul_log hr
  let y2 : Fin 2 → ℂ := fun j => rowLogRatioSq r (Fin.castLE (by decide) j)
  have hy2 : LinearIndependent ℚ y2 :=
    (linIndep_rowLogRatioSq hr hden).comp _ (Fin.castLE_injective _)
  obtain ⟨i, j, htrans⟩ := h4E (colLogRatTwo r) y2 (linIndep_colLogRatTwo hr hden) hy2
  fin_cases i <;> fin_cases j
  · exfalso
    change Transcendental ℚ (Complex.exp (colLogRatTwo r 0 * y2 0)) at htrans
    have hval : Complex.exp (colLogRatTwo r 0 * y2 0) = (r : ℂ) := by
      simp only [colLogRatTwo, y2, rowLogRatioSq, Fin.castLE_zero, Matrix.cons_val_zero, mul_one,
        ← Complex.ofReal_exp, Real.exp_log hr0]
      norm_cast
    rw [hval] at htrans
    exact not_transcendental_ratCast_C r htrans
  · exfalso
    change Transcendental ℚ (Complex.exp (colLogRatTwo r 0 * y2 1)) at htrans
    have hval : Complex.exp (colLogRatTwo r 0 * y2 1) = ((2 : ℚ) : ℂ) := by
      have harg : colLogRatTwo r 0 * y2 1 = ((Real.log 2 : ℝ) : ℂ) := by
        simp only [colLogRatTwo, y2, rowLogRatioSq]
        change ((Real.log (r : ℝ) : ℝ) : ℂ) * ((logRatio r : ℝ) : ℂ) = _
        rw [← Complex.ofReal_mul, mul_comm, hmul]
      rw [harg, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hval] at htrans
    exact not_transcendental_ratCast_C 2 htrans
  · exfalso
    change Transcendental ℚ (Complex.exp (colLogRatTwo r 1 * y2 0)) at htrans
    have hval : Complex.exp (colLogRatTwo r 1 * y2 0) = ((2 : ℚ) : ℂ) := by
      simp only [colLogRatTwo, y2, rowLogRatioSq, Fin.castLE_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hval] at htrans
    exact not_transcendental_ratCast_C 2 htrans
  · change Transcendental ℚ (Complex.exp (colLogRatTwo r 1 * y2 1)) at htrans
    have harg : colLogRatTwo r 1 * y2 1 = ((Real.log 2 * logRatio r : ℝ) : ℂ) := by
      simp only [colLogRatTwo, y2, rowLogRatioSq]
      change ((Real.log 2 : ℝ) : ℂ) * ((logRatio r : ℝ) : ℂ) = _
      rw [← Complex.ofReal_mul]
    rw [harg, cexp_logTwo_mul_eq_two_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans

/-! ### Pure `5 × 4` Waldschmidt `trdeg ≥ 2` Engine (`gm_trdeg_two_five_four`) & 6-Value Collapse -/

section PureGmFiveFourEngine

open Polynomial PiTower.PiTowerTrdegTwo

private def gmGridPt (x : Fin 5 → ℂ) (s : Fin 5 → ℕ) : ℂ :=
  ∑ i : Fin 5, (s i : ℂ) * x i

private def gmFreq (y : Fin 4 → ℂ) (μ : Fin 4 → ℕ) : ℂ :=
  ∑ j : Fin 4, (μ j : ℂ) * y j

private def gmWord (E : Fin 5 → Fin 4 → ℂ) (s : Fin 5 → ℕ) (μ : Fin 4 → ℕ) : ℂ :=
  ∏ q : Fin 5 × Fin 4, E q.1 q.2 ^ (s q.1 * μ q.2)

private def gmParamT (S L1 : ℕ) : ℕ := 20 * S * L1

private def gmWordLen (D h S L1 : ℕ) : ℕ :=
  D ^ 20 * (D * h) ^ gmParamT S L1

private theorem rep_gmWord {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]} {δ h : ℕ}
    {E : Fin 5 → Fin 4 → ℂ}
    (hgE : ∀ i j, Rep θ β b 1 δ h (E i j))
    (hbδ : b.natDegree ≤ δ) (hbh : polyLen b ≤ h) (hD : 1 ≤ D) (_hh : 1 ≤ h)
    {S L1 : ℕ} (s : Fin 5 → ℕ) (μ : Fin 4 → ℕ)
    (hs : ∀ i, s i ≤ S) (hμ : ∀ j, μ j ≤ L1) :
    Rep θ β b (gmParamT S L1) (δ * gmParamT S L1) (gmWordLen D h S L1) (gmWord E s μ) := by
  have hE : ∀ q ∈ (Finset.univ : Finset (Fin 5 × Fin 4)),
      Rep θ β b (s q.1 * μ q.2) (s q.1 * μ q.2 * δ) ((D * h) ^ (s q.1 * μ q.2))
        (E q.1 q.2 ^ (s q.1 * μ q.2)) := by
    intro q _
    have h1 := (hgE q.1 q.2).pow (s q.1 * μ q.2)
    rw [mul_one] at h1
    exact h1
  have hprod := rep_prod (Finset.univ : Finset (Fin 5 × Fin 4))
    (fun q => E q.1 q.2 ^ (s q.1 * μ q.2)) (fun q => s q.1 * μ q.2) hE
  have hcard : (Finset.univ : Finset (Fin 5 × Fin 4)).card = 20 := by simp
  rw [hcard] at hprod
  have he_le : ∑ q : Fin 5 × Fin 4, s q.1 * μ q.2 ≤ 20 * S * L1 := by
    calc ∑ q : Fin 5 × Fin 4, s q.1 * μ q.2 ≤ ∑ _q : Fin 5 × Fin 4, S * L1 :=
          Finset.sum_le_sum fun q _ => Nat.mul_le_mul (hs q.1) (hμ q.2)
      _ = 20 * S * L1 := by simp [mul_assoc]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he_le
  have hpad := hprod.pad k
  unfold gmWordLen gmParamT gmWord
  rw [hk]
  refine hpad.mono ?_ ?_
  · calc k * b.natDegree + (∑ q : Fin 5 × Fin 4, s q.1 * μ q.2) * δ
        ≤ k * δ + (∑ q : Fin 5 × Fin 4, s q.1 * μ q.2) * δ :=
          Nat.add_le_add_right (Nat.mul_le_mul_left k hbδ) _
      _ = δ * ((∑ q : Fin 5 × Fin 4, s q.1 * μ q.2) + k) := by ring
  · have h1 : polyLen b ^ k ≤ (D * h) ^ k :=
      Nat.pow_le_pow_left (hbh.trans (Nat.le_mul_of_pos_left h hD)) k
    calc polyLen b ^ k * (D ^ 20 * (D * h) ^ ∑ q : Fin 5 × Fin 4, s q.1 * μ q.2)
        ≤ (D * h) ^ k * (D ^ 20 * (D * h) ^ ∑ q : Fin 5 × Fin 4, s q.1 * μ q.2) :=
          Nat.mul_le_mul_right _ h1
      _ = D ^ 20 * (D * h) ^ ((∑ q : Fin 5 × Fin 4, s q.1 * μ q.2) + k) := by ring

private theorem gm_siegel_step {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]}
    {E : Fin 5 → Fin 4 → ℂ} {S L1 T d B : ℕ}
    (hw : ∀ (s : Fin 5 → Fin S) (μ : Fin 4 → Fin (L1 + 1)),
      Rep θ β b T d B (gmWord E (fun i => (s i : ℕ)) (fun j => (μ j : ℕ))))
    (_hS : 1 ≤ S) (_hD : 1 ≤ D) (hB : 1 ≤ B)
    (hcount : 2 * (S ^ 5 * D ^ 2 * (2 * d + 1)) ≤ (L1 + 1) ^ 4 * (d + 1)) :
    ∃ p : (Fin 4 → Fin (L1 + 1)) → ℤ[X],
      (∃ μ, p μ ≠ 0) ∧ (∀ μ, (p μ).natDegree ≤ d) ∧
      (∀ μ, polyLen (p μ) ≤ (d + 1) * ((L1 + 1) ^ 4 * (d + 1) * B)) ∧
      ∀ (s : Fin 5 → Fin S) (j : Fin D),
        (aeval θ b) ^ T * (∑ μ, aeval θ (p μ) *
          gmWord E (fun i => (s i : ℕ)) (fun k => (μ k : ℕ))) * β j = 0 := by
  classical
  choose Q hQd hQl hQ using hw
  let A : ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) →
      ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) → ℤ := fun r c =>
    if (c.2 : ℕ) ≤ (r.2.2.2 : ℕ) then
      (Q r.1 c.1 r.2.1 r.2.2.1).coeff ((r.2.2.2 : ℕ) - (c.2 : ℕ))
    else 0
  have hcardι : Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) =
      S ^ 5 * D ^ 2 * (2 * d + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  have hcardκ : Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) =
      (L1 + 1) ^ 4 * (d + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hA : ∀ r c, |A r c| ≤ (B : ℤ) := by
    intro r c
    simp only [A]
    split_ifs with hle
    · have h1 := natAbs_coeff_le_polyLen (Q r.1 c.1 r.2.1 r.2.2.1) ((r.2.2.2 : ℕ) - (c.2 : ℕ))
      have h2 := hQl r.1 c.1 r.2.1 r.2.2.1
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1.trans h2
    · simp
  have hK1 : 1 ≤ Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B := by
    rw [hcardκ]
    exact Nat.mul_pos (by positivity) hB
  have hM0 : Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) ≠ 0 := by
    rw [hcardι]
    have : 0 < S ^ 5 * D ^ 2 * (2 * d + 1) := by positivity
    omega
  have hMN2 : 2 * Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) ≤
      Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) := by
    rw [hcardι, hcardκ]
    exact hcount
  have hcard :
      (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B *
          (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B) + 1) ^
        Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) <
      (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B + 1) ^
        Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) := by
    refine PiTower.SiegelAndSubharmonicBounds.siegel_height_criterion hK1 (by omega) ?_
    calc (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B) ^
          Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1))
        < (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B + 1) ^
          Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) :=
          Nat.pow_lt_pow_left (Nat.lt_succ_self _) hM0
      _ ≤ (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B + 1) ^
          (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) -
            Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1))) :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  obtain ⟨c, ⟨c0, hc0⟩, hcH, hcz⟩ :=
    PiTower.SiegelAndSubharmonicBounds.siegel_pigeonhole_int A B _ hA hcard
  rw [hcardκ] at hcH
  let p : (Fin 4 → Fin (L1 + 1)) → ℤ[X] := fun μ =>
    ∑ k : Fin (d + 1), C (c (μ, k)) * X ^ (k : ℕ)
  have hpcoeff : ∀ μ (k : Fin (d + 1)), (p μ).coeff (k : ℕ) = c (μ, k) := by
    intro μ k
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      have hne : ¬ ((k : ℕ) = (k' : ℕ)) := fun hkk => hk' (Fin.ext hkk.symm)
      simp [hne]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  refine ⟨p, ⟨c0.1, ?_⟩, ?_, ?_, ?_⟩
  · intro h0
    have h1 := hpcoeff c0.1 c0.2
    rw [h0, Polynomial.coeff_zero] at h1
    exact hc0 h1.symm
  · intro μ
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.isLt)
  · intro μ
    refine (polyLen_sum_le _ _).trans ?_
    calc ∑ k : Fin (d + 1), polyLen (C (c (μ, k)) * X ^ (k : ℕ))
        ≤ ∑ _k : Fin (d + 1), (L1 + 1) ^ 4 * (d + 1) * B := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [polyLen_C_mul_X_pow]
          have h1 := hcH (μ, k)
          rw [Int.abs_eq_natAbs] at h1
          exact_mod_cast h1
      _ = (d + 1) * ((L1 + 1) ^ 4 * (d + 1) * B) := by simp
  · intro s j
    have hpoly : ∀ i : Fin D,
        ∑ μ : Fin 4 → Fin (L1 + 1), p μ * Q s μ i j = 0 := by
      intro i
      ext n
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
      have hterm : ∀ μ : Fin 4 → Fin (L1 + 1),
          (p μ * Q s μ i j).coeff n =
            ∑ k : Fin (d + 1), c (μ, k) *
              (if (k : ℕ) ≤ n then (Q s μ i j).coeff (n - (k : ℕ)) else 0) := by
        intro μ
        simp only [p, Finset.sum_mul, Polynomial.finsetSum_coeff, mul_assoc,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      simp only [hterm]
      by_cases hn : n < 2 * d + 1
      · have h1 := hcz (s, i, j, ⟨n, hn⟩)
        rw [Fintype.sum_prod_type] at h1
        refine Eq.trans
          (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun k _ => ?_) h1
        exact mul_comm _ _
      · refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun k _ => ?_
        have hk : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.isLt
        have hdeg : (Q s μ i j).natDegree < n - (k : ℕ) :=
          lt_of_le_of_lt (hQd s μ i j) (by omega)
        have hle : (k : ℕ) ≤ n := by omega
        simp only [hle, ↓reduceIte, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    calc (aeval θ b) ^ T * (∑ μ, aeval θ (p μ) *
          gmWord E (fun i => (s i : ℕ)) (fun k => (μ k : ℕ))) * β j
        = ∑ μ : Fin 4 → Fin (L1 + 1), aeval θ (p μ) *
            ((aeval θ b) ^ T * gmWord E (fun i => (s i : ℕ)) (fun k => (μ k : ℕ)) * β j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun μ _ => by ring
      _ = ∑ μ : Fin 4 → Fin (L1 + 1), aeval θ (p μ) * ∑ i, aeval θ (Q s μ i j) * β i :=
          Finset.sum_congr rfl fun μ _ => by rw [hQ s μ j]
      _ = ∑ i, aeval θ (∑ μ : Fin 4 → Fin (L1 + 1), p μ * Q s μ i j) * β i := by
          simp_rw [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun μ _ => by ring
      _ = 0 := by simp [hpoly]

private noncomputable def gmAuxFun (θ : ℂ) (y : Fin 4 → ℂ) {L1 : ℕ}
    (p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]) : ℂ → ℂ :=
  fun z => ∑ μ : Fin 4 → Fin (L1 + 1),
    aeval θ (p μ) * Complex.exp (gmFreq y (fun j => (μ j : ℕ)) * z)

private theorem differentiable_gmAuxFun (θ : ℂ) (y : Fin 4 → ℂ) {L1 : ℕ}
    (p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]) : Differentiable ℂ (gmAuxFun θ y p) := by
  unfold gmAuxFun
  refine Differentiable.fun_sum fun μ _ => ?_
  exact (differentiable_const _).mul
    (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))

private theorem gmAuxFun_gridPt (θ : ℂ) (x : Fin 5 → ℂ) (y : Fin 4 → ℂ) {L1 : ℕ}
    (p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]) (s : Fin 5 → ℕ) :
    gmAuxFun θ y p (gmGridPt x s) =
      ∑ μ : Fin 4 → Fin (L1 + 1),
        aeval θ (p μ) * gmWord (fun i j => Complex.exp (x i * y j)) s (fun j => (μ j : ℕ)) := by
  unfold gmAuxFun gmWord
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  have hsum : gmFreq y (fun j => (μ j : ℕ)) * gmGridPt x s =
      ∑ q : Fin 5 × Fin 4, ((s q.1 * (μ q.2 : ℕ) : ℕ) : ℂ) * (x q.1 * y q.2) := by
    unfold gmFreq gmGridPt
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hsum, Complex.exp_sum]
  exact Finset.prod_congr rfl fun q _ => Complex.exp_nat_mul _ _

private theorem norm_gmGridPt_le (x : Fin 5 → ℂ) (s : Fin 5 → ℕ) {S : ℕ} (hs : ∀ i, s i ≤ S)
    {X : ℝ} (hX : ∑ i, ‖x i‖ ≤ X) : ‖gmGridPt x s‖ ≤ S * X := by
  unfold gmGridPt
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(s i : ℂ) * x i‖ ≤ ∑ i, (S : ℝ) * ‖x i‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs i) (norm_nonneg _)
    _ = S * ∑ i, ‖x i‖ := by rw [Finset.mul_sum]
    _ ≤ S * X := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)

private theorem norm_gmFreq_le (y : Fin 4 → ℂ) (μ : Fin 4 → ℕ) {L1 : ℕ} (hμ : ∀ j, μ j ≤ L1)
    {Y : ℝ} (hY : ∑ j, ‖y j‖ ≤ Y) : ‖gmFreq y μ‖ ≤ L1 * Y := by
  unfold gmFreq
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖(μ j : ℂ) * y j‖ ≤ ∑ j, (L1 : ℝ) * ‖y j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hμ j) (norm_nonneg _)
    _ = L1 * ∑ j, ‖y j‖ := by rw [Finset.mul_sum]
    _ ≤ L1 * Y := mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg _)

private theorem gmGridPt_injective {x : Fin 5 → ℂ} (hx : LinearIndependent ℚ x) :
    Function.Injective (gmGridPt x) := by
  intro s s' hEq
  rw [Fintype.linearIndependent_iff] at hx
  have hg := hx (fun i => (s i : ℚ) - (s' i : ℚ)) (by
    simp only [gmGridPt] at hEq
    simp only [Rat.smul_def]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hEq, sub_self])
  funext i
  exact_mod_cast sub_eq_zero.mp (hg i)

private theorem gmFreq_injective {y : Fin 4 → ℂ} (hy : LinearIndependent ℚ y) :
    Function.Injective (gmFreq y) := by
  intro μ μ' hEq
  rw [Fintype.linearIndependent_iff] at hy
  have hg := hy (fun j => (μ j : ℚ) - (μ' j : ℚ)) (by
    simp only [gmFreq] at hEq
    simp only [Rat.smul_def]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hEq, sub_self])
  funext j
  exact_mod_cast sub_eq_zero.mp (hg j)

private theorem norm_gmAuxFun_le {θ : ℂ} {y : Fin 4 → ℂ} {L1 : ℕ}
    {p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]} {Pmax : ℝ}
    (hp : ∀ μ, ‖aeval θ (p μ)‖ ≤ Pmax) {Rm Y : ℝ} (_hRm0 : 0 ≤ Rm)
    (hY : ∑ j, ‖y j‖ ≤ Y) {z : ℂ} (hz : ‖z‖ ≤ Rm) :
    ‖gmAuxFun θ y p z‖ ≤ (((L1 + 1) ^ 4 : ℕ) : ℝ) * Pmax * Real.exp (L1 * Y * Rm) := by
  have hterm : ∀ μ : Fin 4 → Fin (L1 + 1),
      ‖aeval θ (p μ) * Complex.exp (gmFreq y (fun j => (μ j : ℕ)) * z)‖ ≤
        Pmax * Real.exp (L1 * Y * Rm) := by
    intro μ
    rw [norm_mul]
    have h2 : ‖Complex.exp (gmFreq y (fun j => (μ j : ℕ)) * z)‖ ≤ Real.exp (L1 * Y * Rm) := by
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul]
      have hω := norm_gmFreq_le y _ (fun j => Nat.lt_succ_iff.mp (μ j).isLt) hY
      exact mul_le_mul hω hz (norm_nonneg _) ((norm_nonneg _).trans hω)
    exact mul_le_mul (hp μ) h2 (norm_nonneg _) ((norm_nonneg _).trans (hp μ))
  unfold gmAuxFun
  refine (norm_sum_le _ _).trans ?_
  calc ∑ μ : Fin 4 → Fin (L1 + 1),
        ‖aeval θ (p μ) * Complex.exp (gmFreq y (fun j => (μ j : ℕ)) * z)‖
      ≤ ∑ _μ : Fin 4 → Fin (L1 + 1), Pmax * Real.exp (L1 * Y * Rm) :=
        Finset.sum_le_sum fun μ _ => hterm μ
    _ = (((L1 + 1) ^ 4 : ℕ) : ℝ) * Pmax * Real.exp (L1 * Y * Rm) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

private theorem gmAuxFun_ne_zero {θ : ℂ} (hθ : Transcendental ℚ θ) {y : Fin 4 → ℂ}
    (hy : LinearIndependent ℚ y) {L1 : ℕ}
    {p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]} (hp : ∃ μ, p μ ≠ 0) :
    ∃ z : ℂ, (∑ μ : Fin 4 → Fin (L1 + 1),
      (Polynomial.C (aeval θ (p μ)) : ℂ[X]).eval z *
        Complex.exp (gmFreq y (fun j => (μ j : ℕ)) * z)) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  obtain ⟨μ0, hμ0⟩ := hp
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin 4 → Fin (L1 + 1))),
      ∀ b ∈ (Finset.univ : Finset (Fin 4 → Fin (L1 + 1))),
      gmFreq y (fun j => (a j : ℕ)) = gmFreq y (fun j => (b j : ℕ)) → a = b := by
    intro a _ b _ hab
    have h1 := gmFreq_injective hy hab
    funext j
    exact Fin.ext (congrFun h1 j)
  have hzero := PiTower.TijdemanZeroEstimate.expPoly_eq_zero_forall_imp
    (Finset.univ : Finset (Fin 4 → Fin (L1 + 1)))
    (fun μ => (Polynomial.C (aeval θ (p μ)) : ℂ[X]))
    (fun μ => gmFreq y (fun j => (μ j : ℕ))) hinj hall μ0 (Finset.mem_univ _)
  have hc0 := congrArg (fun q : ℂ[X] => q.coeff 0) hzero
  simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at hc0
  exact aeval_ne_zero_of_transcendental hθ hμ0 hc0

private theorem gm_exists_grid_ne_zero {θ : ℂ} (hθ : Transcendental ℚ θ)
    {x : Fin 5 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) {L1 : ℕ}
    {p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]} (hp : ∃ μ, p μ ≠ 0)
    {S1 : ℕ} {X Y : ℝ} (hX : ∑ i, ‖x i‖ ≤ X) (hY : ∑ j, ‖y j‖ ≤ Y)
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 4 : ℕ) : ℝ) + 9 * (S1 * X) * (L1 * Y) < (S1 : ℝ) ^ 5) :
    ∃ s : Fin 5 → Fin S1, gmAuxFun θ y p (gmGridPt x (fun i => (s i : ℕ))) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hX0 : 0 ≤ X := (Finset.sum_nonneg fun i _ => norm_nonneg (x i)).trans hX
  have hY0 : 0 ≤ Y := (Finset.sum_nonneg fun j _ => norm_nonneg (y j)).trans hY
  have hinj : Function.Injective (fun s : Fin 5 → Fin S1 => gmGridPt x (fun i => (s i : ℕ))) := by
    intro s s' hss
    have h1 := gmGridPt_injective hx hss
    funext i
    exact Fin.ext (congrFun h1 i)
  let Z : Finset ℂ := Finset.univ.image (fun s : Fin 5 → Fin S1 => gmGridPt x (fun i => (s i : ℕ)))
  have hZcard : Z.card = S1 ^ 5 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hZnorm : ∀ c ∈ Z, ‖c‖ ≤ (S1 : ℝ) * X := by
    intro c hc
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
    exact norm_gmGridPt_le x _ (fun i => (s i).isLt.le) hX
  have hZzero : ∀ c ∈ Z, (∑ μ : Fin 4 → Fin (L1 + 1),
      (Polynomial.C (aeval θ (p μ)) : ℂ[X]).eval c *
        Complex.exp (gmFreq y (fun j => (μ j : ℕ)) * c)) = 0 := by
    intro c hc
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
    simpa [gmAuxFun] using hall s
  have hω : ∀ μ : Fin 4 → Fin (L1 + 1), ‖gmFreq y (fun j => (μ j : ℕ))‖ ≤ (L1 : ℝ) * Y :=
    fun μ => norm_gmFreq_le y _ (fun j => Nat.lt_succ_iff.mp (μ j).isLt) hY
  have hr : (0 : ℝ) ≤ (S1 : ℝ) * X := mul_nonneg (Nat.cast_nonneg _) hX0
  have hΩ : (0 : ℝ) ≤ (L1 : ℝ) * Y := mul_nonneg (Nat.cast_nonneg _) hY0
  have hbound := PiTower.TijdemanZeroEstimate.tijdeman_fintype_simple_zero_count_bound
    (fun μ : Fin 4 → Fin (L1 + 1) => (Polynomial.C (aeval θ (p μ)) : ℂ[X]))
    (fun μ : Fin 4 → Fin (L1 + 1) => gmFreq y (fun j => (μ j : ℕ)))
    (fun _ => 0) (fun _ => by simp) (gmAuxFun_ne_zero hθ hy hp) hr hω Z hZnorm hZzero
  have hrat := PiTower.TijdemanZeroEstimate.rat_bound_of_log_bound hr hΩ hbound
  have hsum : (∑ _μ : Fin 4 → Fin (L1 + 1), (0 + 1)) = (L1 + 1) ^ 4 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul, zero_add, mul_one]
  rw [hsum, hZcard] at hrat
  push_cast at hrat htij
  linarith

private theorem gm_schwarz_grid_bound {θ : ℂ} {x : Fin 5 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) {L1 : ℕ}
    {p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]}
    {S0 S1 : ℕ} (hS : S0 ≤ S1) (hS1 : 1 ≤ S1) {X : ℝ} (hX0 : 0 < X) (hX : ∑ i, ‖x i‖ ≤ X)
    (hzero : ∀ s : Fin 5 → Fin S0, gmAuxFun θ y p (gmGridPt x (fun i => (s i : ℕ))) = 0)
    {Bc : ℝ} (hBc : 0 ≤ Bc) (hcirc : ∀ w : ℂ, ‖w‖ = 5 * (S1 * X) → ‖gmAuxFun θ y p w‖ ≤ Bc)
    (s : Fin 5 → Fin S1) :
    ‖gmAuxFun θ y p (gmGridPt x (fun i => (s i : ℕ)))‖ * 2 ^ (S0 ^ 5) ≤ Bc := by
  classical
  have hinj : Function.Injective (fun s : Fin 5 → Fin S0 => gmGridPt x (fun i => (s i : ℕ))) := by
    intro s s' hss
    have h1 := gmGridPt_injective hx hss
    funext i
    exact Fin.ext (congrFun h1 i)
  let Z : Finset ℂ := Finset.univ.image (fun s : Fin 5 → Fin S0 => gmGridPt x (fun i => (s i : ℕ)))
  have hZcard : Z.card = S0 ^ 5 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hr0 : (0 : ℝ) < (S1 : ℝ) * X := mul_pos (by exact_mod_cast hS1) hX0
  have hZnorm : ∀ c ∈ Z, ‖c‖ ≤ (S1 : ℝ) * X := by
    intro c hc
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
    exact norm_gmGridPt_le x _ (fun i => ((t i).isLt.le).trans hS) hX
  have hZzero : ∀ c ∈ Z, gmAuxFun θ y p c = 0 := by
    intro c hc
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
    exact hzero t
  have hz0 : ‖gmGridPt x (fun i => (s i : ℕ))‖ ≤ (S1 : ℝ) * X :=
    norm_gmGridPt_le x _ (fun i => (s i).isLt.le) hX
  have hsch := PiTower.SchneiderEngine.schwarz_interpolation_bound
    (differentiable_gmAuxFun θ y p) Z hZzero hr0.le
    (by linarith : (S1 : ℝ) * X < 5 * ((S1 : ℝ) * X)) hBc hZnorm hz0 hcirc
  have hratio : (2 * ((S1 : ℝ) * X)) / (5 * ((S1 : ℝ) * X) - (S1 : ℝ) * X) = 1 / 2 := by
    field_simp; ring
  rw [hratio, hZcard] at hsch
  have h2pos : (0 : ℝ) < 2 ^ (S0 ^ 5) := by positivity
  calc ‖gmAuxFun θ y p (gmGridPt x (fun i => (s i : ℕ)))‖ * 2 ^ (S0 ^ 5)
      ≤ Bc * (1 / 2) ^ (S0 ^ 5) * 2 ^ (S0 ^ 5) := mul_le_mul_of_nonneg_right hsch h2pos.le
    _ = Bc := by rw [mul_assoc, ← mul_pow]; norm_num

private def gmParamN (δ S L1 : ℕ) : ℕ := (L1 + 1) ^ 4 * (δ * gmParamT S L1 + 1)

private def gmFinalNat (D δ h Θn Xn Yn ρn S L1 : ℕ) : ℕ :=
  (h * Θn ^ δ) ^ gmParamT S L1 *
    (gmParamN δ S L1 ^ 2 * gmWordLen D h S L1 * Θn ^ (δ * gmParamT S L1) *
      3 ^ (5 * S * Xn * L1 * Yn)) *
    (D.factorial * (gmParamN δ S L1 ^ 2 * gmWordLen D h S L1 ^ 2) ^ D *
      Θn ^ (2 * D * δ * gmParamT S L1) * ρn)

private theorem gmParamT_mono {S0 S1 : ℕ} (hS : S0 ≤ S1) (L1 : ℕ) :
    gmParamT S0 L1 ≤ gmParamT S1 L1 :=
  Nat.mul_le_mul_right L1 (Nat.mul_le_mul_left 20 hS)

private theorem gmParamN_mono (δ : ℕ) {S0 S1 : ℕ} (hS : S0 ≤ S1) (L1 : ℕ) :
    gmParamN δ S0 L1 ≤ gmParamN δ S1 L1 :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (gmParamT_mono hS L1)) _)

private theorem gmWordLen_mono {D h : ℕ} (hD : 1 ≤ D) (hh : 1 ≤ h) {S0 S1 : ℕ} (hS : S0 ≤ S1)
    (L1 : ℕ) : gmWordLen D h S0 L1 ≤ gmWordLen D h S1 L1 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.mul_pos hD hh) (gmParamT_mono hS L1))

private theorem one_le_gmWordLen {D h : ℕ} (hD : 1 ≤ D) (hh : 1 ≤ h) (S L1 : ℕ) :
    1 ≤ gmWordLen D h S L1 := by
  unfold gmWordLen
  exact Nat.succ_le_of_lt (by positivity)

private theorem gm_core_step {θ : ℂ} (hθ : Transcendental ℚ θ) {x : Fin 5 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {D : ℕ} (hD : 1 ≤ D) {β : Fin D → ℂ} {b : ℤ[X]} (hb : b ≠ 0)
    (hβ : ∀ q : Fin D → ℤ[X], ∑ i, aeval θ (q i) * β i = 0 → ∀ i, q i = 0)
    {δ h : ℕ} (hbδ : b.natDegree ≤ δ) (hbh : polyLen b ≤ h) (hh : 1 ≤ h)
    (hgE : ∀ i j, Rep θ β b 1 δ h (Complex.exp (x i * y j)))
    {Θn Xn Yn ρn : ℕ} (hΘ1 : 1 ≤ Θn) (hΘ : ‖θ‖ ≤ Θn) (hX1 : 1 ≤ Xn)
    (hX : ∑ i, ‖x i‖ ≤ Xn) (hY : ∑ j, ‖y j‖ ≤ Yn) (k0 : Fin D)
    (hρ : ∑ j, ‖β j‖ ≤ ρn * ‖β k0‖)
    {S0 S1 L1 : ℕ} (hS0 : 1 ≤ S0) (hS01 : S0 ≤ S1)
    (hcount : 2 * (S0 ^ 5 * D ^ 2 * (2 * (δ * gmParamT S0 L1) + 1)) ≤
      (L1 + 1) ^ 4 * (δ * gmParamT S0 L1 + 1))
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 4 : ℕ) : ℝ) + 9 * (S1 * Xn) * (L1 * Yn) < (S1 : ℝ) ^ 5) :
    ∃ P : ℤ[X], P ≠ 0 ∧
      P.natDegree ≤ 2 * D * δ * gmParamT S1 L1 ∧
      polyLen P ≤ D.factorial * (gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 ^ 2) ^ D ∧
      ‖aeval θ P‖ * 2 ^ (S0 ^ 5) ≤ (gmFinalNat D δ h Θn Xn Yn ρn S1 L1 : ℝ) := by
  classical
  have hS1 : 1 ≤ S1 := hS0.trans hS01
  have hT01 := gmParamT_mono hS01 L1
  have hN01 := gmParamN_mono δ hS01 L1
  have hB01 := gmWordLen_mono hD hh hS01 L1
  have hB0 := one_le_gmWordLen hD hh S0 L1
  have hB1 := one_le_gmWordLen hD hh S1 L1
  have hβk : β k0 ≠ 0 := beta_ne_zero hβ k0
  have hbθ : aeval θ b ≠ 0 := aeval_ne_zero_of_transcendental hθ hb
  have hΘ1' : (1 : ℝ) ≤ (Θn : ℝ) := by exact_mod_cast hΘ1
  have hw0 : ∀ (s : Fin 5 → Fin S0) (μ : Fin 4 → Fin (L1 + 1)),
      Rep θ β b (gmParamT S0 L1) (δ * gmParamT S0 L1) (gmWordLen D h S0 L1)
        (gmWord (fun i j => Complex.exp (x i * y j)) (fun i => (s i : ℕ))
          (fun j => (μ j : ℕ))) :=
    fun s μ => rep_gmWord hgE hbδ hbh hD hh _ _ (fun i => (s i).isLt.le)
      (fun j => Nat.lt_succ_iff.mp (μ j).isLt)
  obtain ⟨p, hpne, hpdeg, hplen, hpzero⟩ := gm_siegel_step hw0 hS0 hD hB0 hcount
  have hzero : ∀ s : Fin 5 → Fin S0, gmAuxFun θ y p (gmGridPt x (fun i => (s i : ℕ))) = 0 := by
    intro s
    rw [gmAuxFun_gridPt]
    have h1 := hpzero s k0
    have h2 := (mul_eq_zero.mp h1).resolve_right hβk
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hbθ)
  obtain ⟨s1, hs1⟩ := gm_exists_grid_ne_zero hθ hx hy hpne (S1 := S1) hX hY htij
  obtain ⟨Lp, hLp⟩ : ∃ Lp : ℕ, Lp = (δ * gmParamT S0 L1 + 1) *
      ((L1 + 1) ^ 4 * (δ * gmParamT S0 L1 + 1) * gmWordLen D h S0 L1) := ⟨_, rfl⟩
  rw [← hLp] at hplen
  have hpnorm : ∀ μ, ‖aeval θ (p μ)‖ ≤ (Lp : ℝ) * (Θn : ℝ) ^ (δ * gmParamT S0 L1) := by
    intro μ
    refine (norm_aeval_le_polyLen θ (p μ) hΘ1' hΘ (hpdeg μ)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hplen μ) (by positivity)
  have hX1' : (1 : ℝ) ≤ (Xn : ℝ) := by exact_mod_cast hX1
  have hXpos : (0 : ℝ) < (Xn : ℝ) := by linarith
  have hRm0 : (0 : ℝ) ≤ 5 * ((S1 : ℝ) * (Xn : ℝ)) := by positivity
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = (((L1 + 1) ^ 4 : ℕ) : ℝ) *
      ((Lp : ℝ) * (Θn : ℝ) ^ (δ * gmParamT S0 L1)) *
      Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ)))) := ⟨_, rfl⟩
  have hBc0 : 0 ≤ Bc := by rw [hBc]; positivity
  have hcirc : ∀ w : ℂ, ‖w‖ = 5 * ((S1 : ℝ) * (Xn : ℝ)) → ‖gmAuxFun θ y p w‖ ≤ Bc := by
    intro w hw
    rw [hBc]
    exact norm_gmAuxFun_le hpnorm hRm0 hY (le_of_eq hw)
  have hsch := gm_schwarz_grid_bound hx hS01 hS1 hXpos hX hzero hBc0 hcirc s1
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℂ, ξ = gmAuxFun θ y p (gmGridPt x (fun i => (s1 i : ℕ))) := ⟨_, rfl⟩
  rw [← hξdef] at hsch hs1
  have hξrep : Rep θ β b (gmParamT S1 L1) (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)
      ((L1 + 1) ^ 4 * (Lp * gmWordLen D h S1 L1)) ξ := by
    rw [hξdef, gmAuxFun_gridPt]
    have h1 := rep_sum (θ := θ) (β := β) (b := b)
      (Finset.univ : Finset (Fin 4 → Fin (L1 + 1)))
      (fun μ => aeval θ (p μ) * gmWord (fun i j => Complex.exp (x i * y j))
        (fun i => (s1 i : ℕ)) (fun j => (μ j : ℕ)))
      (T := gmParamT S1 L1) (d := δ * gmParamT S0 L1 + δ * gmParamT S1 L1)
      (h := Lp * gmWordLen D h S1 L1)
      (fun μ _ => ((rep_gmWord hgE hbδ hbh hD hh _ _ (fun i => (s1 i).isLt.le)
          (fun j => Nat.lt_succ_iff.mp (μ j).isLt)).poly_mul (p μ)).mono
          (Nat.add_le_add_right (hpdeg μ) _) (Nat.mul_le_mul_right _ (hplen μ)))
    have hcard : (Finset.univ : Finset (Fin 4 → Fin (L1 + 1))).card = (L1 + 1) ^ 4 := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [hcard] at h1
    exact h1
  have hLp1 : 1 ≤ Lp := by
    rw [hLp]
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by positivity) hB0))
  have hhF : 1 ≤ (L1 + 1) ^ 4 * (Lp * gmWordLen D h S1 L1) :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (Nat.mul_pos hLp1 hB1))
  obtain ⟨P, hPne, hPdeg, hPlen, hPnorm⟩ :=
    norm_step hθ hb hβ hhF hs1 hξrep hΘ1' hΘ k0
  have hF_le : (L1 + 1) ^ 4 * (Lp * gmWordLen D h S1 L1) ≤
      gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 ^ 2 := by
    have e : (L1 + 1) ^ 4 * (Lp * gmWordLen D h S1 L1) =
        gmParamN δ S0 L1 ^ 2 * (gmWordLen D h S0 L1 * gmWordLen D h S1 L1) := by
      rw [hLp]; unfold gmParamN; ring
    rw [e]
    calc gmParamN δ S0 L1 ^ 2 * (gmWordLen D h S0 L1 * gmWordLen D h S1 L1)
        ≤ gmParamN δ S1 L1 ^ 2 * (gmWordLen D h S1 L1 * gmWordLen D h S1 L1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hN01 2) (Nat.mul_le_mul_right _ hB01)
      _ = gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 ^ 2 := by ring
  have hdM_le : D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1) ≤ 2 * D * δ * gmParamT S1 L1 := by
    calc D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)
        ≤ D * (δ * gmParamT S1 L1 + δ * gmParamT S1 L1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hT01) _)
      _ = 2 * D * δ * gmParamT S1 L1 := by ring
  refine ⟨P, hPne, hPdeg.trans hdM_le,
    hPlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le D)), ?_⟩
  have hβpos : 0 < ‖β k0‖ := norm_pos_iff.mpr hβk
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = D.factorial *
      ((L1 + 1) ^ 4 * (Lp * gmWordLen D h S1 L1)) ^ D := ⟨_, rfl⟩
  rw [← hG] at hPnorm
  have h1 : ‖aeval θ P‖ * ‖β k0‖ ≤
      (‖aeval θ b‖ ^ gmParamT S1 L1 * ‖ξ‖ * ((G : ℝ) *
        (Θn : ℝ) ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) * (ρn : ℝ))) * ‖β k0‖ := by
    calc ‖aeval θ P‖ * ‖β k0‖
        ≤ ‖aeval θ b‖ ^ gmParamT S1 L1 * ‖ξ‖ * ((G : ℝ) *
            (Θn : ℝ) ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) * ∑ j, ‖β j‖) := hPnorm
      _ ≤ ‖aeval θ b‖ ^ gmParamT S1 L1 * ‖ξ‖ * ((G : ℝ) *
            (Θn : ℝ) ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) *
            ((ρn : ℝ) * ‖β k0‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ (by positivity)) (by positivity)
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_right h1 hβpos
  have hbnorm : ‖aeval θ b‖ ≤ ((h * Θn ^ δ : ℕ) : ℝ) := by
    refine (norm_aeval_le_polyLen θ b hΘ1' hΘ hbδ).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbh) (by positivity)
  have hexp : Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ)))) ≤
      ((3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) := by
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have he : (L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ))) =
        ((5 * S1 * Xn * L1 * Yn : ℕ) : ℝ) * 1 := by push_cast; ring
    rw [he, Real.exp_nat_mul]
    push_cast
    exact pow_le_pow_left₀ (Real.exp_pos 1).le h3 _
  have hBc_le : Bc ≤ ((gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 *
      Θn ^ (δ * gmParamT S1 L1) * 3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) := by
    have hnat : (L1 + 1) ^ 4 * Lp * Θn ^ (δ * gmParamT S0 L1) ≤
        gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 * Θn ^ (δ * gmParamT S1 L1) := by
      have e : (L1 + 1) ^ 4 * Lp = gmParamN δ S0 L1 ^ 2 * gmWordLen D h S0 L1 := by
        rw [hLp]; unfold gmParamN; ring
      rw [e]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left hN01 2) hB01)
        (Nat.pow_le_pow_right hΘ1 (Nat.mul_le_mul_left _ hT01))
    have hcast : (((L1 + 1) ^ 4 : ℕ) : ℝ) * ((Lp : ℝ) * (Θn : ℝ) ^ (δ * gmParamT S0 L1)) =
        (((L1 + 1) ^ 4 * Lp * Θn ^ (δ * gmParamT S0 L1) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hBc, hcast]
    have hnat' : (((L1 + 1) ^ 4 * Lp * Θn ^ (δ * gmParamT S0 L1) : ℕ) : ℝ) ≤
        ((gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 * Θn ^ (δ * gmParamT S1 L1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    calc (((L1 + 1) ^ 4 * Lp * Θn ^ (δ * gmParamT S0 L1) : ℕ) : ℝ) *
          Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ))))
        ≤ ((gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 * Θn ^ (δ * gmParamT S1 L1) : ℕ) : ℝ) *
          ((3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) :=
          mul_le_mul hnat' hexp (Real.exp_pos _).le (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  have hG_le : (G : ℝ) * (Θn : ℝ) ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) * (ρn : ℝ) ≤
      ((D.factorial * (gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 ^ 2) ^ D *
        Θn ^ (2 * D * δ * gmParamT S1 L1) * ρn : ℕ) : ℝ) := by
    have hnat : G * Θn ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) * ρn ≤
        D.factorial * (gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 ^ 2) ^ D *
          Θn ^ (2 * D * δ * gmParamT S1 L1) * ρn := by
      rw [hG]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le D))
        (Nat.pow_le_pow_right hΘ1 hdM_le))
    exact_mod_cast hnat
  calc ‖aeval θ P‖ * 2 ^ (S0 ^ 5)
      ≤ (‖aeval θ b‖ ^ gmParamT S1 L1 * ‖ξ‖ * ((G : ℝ) *
          (Θn : ℝ) ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) * (ρn : ℝ))) *
          2 ^ (S0 ^ 5) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ‖aeval θ b‖ ^ gmParamT S1 L1 * (‖ξ‖ * 2 ^ (S0 ^ 5)) * ((G : ℝ) *
          (Θn : ℝ) ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) * (ρn : ℝ)) := by ring
    _ ≤ ((h * Θn ^ δ : ℕ) : ℝ) ^ gmParamT S1 L1 *
          ((gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 *
            Θn ^ (δ * gmParamT S1 L1) * 3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) *
          ((D.factorial * (gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 ^ 2) ^ D *
            Θn ^ (2 * D * δ * gmParamT S1 L1) * ρn : ℕ) : ℝ) := by
        refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbnorm _)
          (hsch.trans hBc_le) (by positivity) (by positivity)) hG_le (by positivity) (by positivity)
    _ = (gmFinalNat D δ h Θn Xn Yn ρn S1 L1 : ℝ) := by
        unfold gmFinalNat; push_cast; ring

private theorem gmParamT_le (D M0 : ℕ) {m : ℕ} (_hm : 1 ≤ m) :
    gmParamT (M0 * m ^ 4) (2 * D * m ^ 5) ≤ (40 * D * M0) * m ^ 9 := by
  unfold gmParamT
  exact le_of_eq (by ring)

private theorem gmParamN_le {D : ℕ} (hD : 1 ≤ D) (δ M0 : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    gmParamN δ (M0 * m ^ 4) (2 * D * m ^ 5) ≤
      (81 * D ^ 4 * (δ * (40 * D * M0) + 1)) * m ^ 29 := by
  unfold gmParamN
  have h5 : 1 ≤ m ^ 5 := Nat.one_le_pow _ _ hm
  have h9 : 1 ≤ m ^ 9 := Nat.one_le_pow _ _ hm
  have hT := gmParamT_le D M0 hm
  have a1 : (2 * D * m ^ 5 + 1) ^ 4 ≤ 81 * D ^ 4 * m ^ 20 := by
    have h1 : 2 * D * m ^ 5 + 1 ≤ 3 * D * m ^ 5 := by nlinarith
    calc (2 * D * m ^ 5 + 1) ^ 4 ≤ (3 * D * m ^ 5) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = 81 * D ^ 4 * m ^ 20 := by ring
  have a2 : δ * gmParamT (M0 * m ^ 4) (2 * D * m ^ 5) + 1 ≤ (δ * (40 * D * M0) + 1) * m ^ 9 := by
    calc δ * gmParamT (M0 * m ^ 4) (2 * D * m ^ 5) + 1
        ≤ δ * ((40 * D * M0) * m ^ 9) + m ^ 9 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hT) h9
      _ = (δ * (40 * D * M0) + 1) * m ^ 9 := by ring
  calc (2 * D * m ^ 5 + 1) ^ 4 * (δ * gmParamT (M0 * m ^ 4) (2 * D * m ^ 5) + 1)
      ≤ (81 * D ^ 4 * m ^ 20) * ((δ * (40 * D * M0) + 1) * m ^ 9) := Nat.mul_le_mul a1 a2
    _ = (81 * D ^ 4 * (δ * (40 * D * M0) + 1)) * m ^ 29 := by ring

private theorem ebn_gmParamN {D : ℕ} (hD : 1 ≤ D) (δ M0 : ℕ) :
    EBN (fun m => gmParamN δ (M0 * m ^ 4) (2 * D * m ^ 5)) :=
  ebn_poly _ 29 fun _ hm => gmParamN_le hD δ M0 hm

private theorem ebn_gmWordLen (D h M0 : ℕ) :
    EBN (fun m => gmWordLen D h (M0 * m ^ 4) (2 * D * m ^ 5)) :=
  ebn_mul (ebn_const (D ^ 20))
    (ebn_const_pow (D * h) (40 * D * M0) fun _ hm => gmParamT_le D M0 hm)

private theorem ebn_gmTheta_pow (D M0 Θn k : ℕ) :
    EBN (fun m => Θn ^ (k * gmParamT (M0 * m ^ 4) (2 * D * m ^ 5))) := by
  refine ebn_const_pow Θn (k * (40 * D * M0)) fun m hm => ?_
  calc k * gmParamT (M0 * m ^ 4) (2 * D * m ^ 5)
      ≤ k * ((40 * D * M0) * m ^ 9) := Nat.mul_le_mul_left _ (gmParamT_le D M0 hm)
    _ = k * (40 * D * M0) * m ^ 9 := by ring

private theorem ebn_gmLenBound {D : ℕ} (hD : 1 ≤ D) (δ h M0 : ℕ) :
    EBN (fun m => D.factorial *
      (gmParamN δ (M0 * m ^ 4) (2 * D * m ^ 5) ^ 2 *
        gmWordLen D h (M0 * m ^ 4) (2 * D * m ^ 5) ^ 2) ^ D) :=
  ebn_mul (ebn_const _)
    (ebn_pow (ebn_mul (ebn_pow (ebn_gmParamN hD δ M0) 2) (ebn_pow (ebn_gmWordLen D h M0) 2)) D)

private theorem ebn_gmFinalNat {D : ℕ} (hD : 1 ≤ D) (δ h Θn Xn Yn ρn M0 : ℕ) :
    EBN (fun m => gmFinalNat D δ h Θn Xn Yn ρn (M0 * m ^ 4) (2 * D * m ^ 5)) := by
  unfold gmFinalNat
  refine ebn_mul (ebn_mul ?_ ?_) ?_
  · exact ebn_const_pow (h * Θn ^ δ) (40 * D * M0) fun _ hm => gmParamT_le D M0 hm
  · refine ebn_mul (ebn_mul (ebn_mul (ebn_pow (ebn_gmParamN hD δ M0) 2)
      (ebn_gmWordLen D h M0)) (ebn_gmTheta_pow D M0 Θn δ)) ?_
    exact ebn_const_pow 3 (10 * D * M0 * Xn * Yn) fun _ _ => le_of_eq (by ring)
  · exact ebn_mul (ebn_mul (ebn_gmLenBound hD δ h M0) (ebn_gmTheta_pow D M0 Θn (2 * D * δ)))
      (ebn_const ρn)

private theorem gm_count_ok {D : ℕ} (hD : 1 ≤ D) (m t : ℕ) :
    2 * ((m ^ 4) ^ 5 * D ^ 2 * (2 * t + 1)) ≤
      (2 * D * m ^ 5 + 1) ^ 4 * (t + 1) := by
  have h1 : 2 * ((m ^ 4) ^ 5 * D ^ 2 * (2 * t + 1)) + 2 * ((m ^ 4) ^ 5 * D ^ 2) =
      4 * D ^ 2 * m ^ 20 * (t + 1) := by ring
  have hD24 : D ^ 2 ≤ D ^ 4 := Nat.pow_le_pow_right hD (by norm_num)
  have h4_16 : 4 * D ^ 2 ≤ 16 * D ^ 4 := by nlinarith
  calc 2 * ((m ^ 4) ^ 5 * D ^ 2 * (2 * t + 1))
      ≤ 4 * D ^ 2 * m ^ 20 * (t + 1) := Nat.le.intro h1
    _ ≤ 16 * D ^ 4 * m ^ 20 * (t + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4_16)
    _ = (2 * D * m ^ 5) ^ 4 * (t + 1) := by ring
    _ ≤ (2 * D * m ^ 5 + 1) ^ 4 * (t + 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) 4)

private theorem gm_tijdeman_ok {D : ℕ} (_hD : 1 ≤ D) (Xn Yn : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (5 / 2 : ℝ) * (((2 * D * m ^ 5 + 1) ^ 4 : ℕ) : ℝ) +
        9 * (((405 * D ^ 4 + 18 * D * Xn * Yn + 2) * m ^ 4 : ℕ) * (Xn : ℝ)) *
          (((2 * D * m ^ 5 : ℕ) : ℝ) * (Yn : ℝ)) <
      (((405 * D ^ 4 + 18 * D * Xn * Yn + 2) * m ^ 4 : ℕ) : ℝ) ^ 5 := by
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, M0 = 405 * D ^ 4 + 18 * D * Xn * Yn + 2 := ⟨_, rfl⟩
  rw [← hM0]
  have hM1 : 1 ≤ M0 := by omega
  have hconst : 405 * D ^ 4 + 36 * D * M0 * Xn * Yn < 2 * M0 ^ 5 := by
    have h25 : M0 ^ 2 ≤ M0 ^ 5 := Nat.pow_le_pow_right hM1 (by norm_num)
    have h3 : 405 * D ^ 4 ≤ M0 * (405 * D ^ 4) := Nat.le_mul_of_pos_left _ hM1
    have h4 : M0 ^ 2 = M0 * (405 * D ^ 4) + M0 * (18 * D * Xn * Yn) + 2 * M0 := by
      rw [sq]
      nth_rewrite 2 [hM0]
      ring
    have h5 : 36 * D * M0 * Xn * Yn = 2 * (M0 * (18 * D * Xn * Yn)) := by ring
    omega
  have h5 : 1 ≤ m ^ 5 := Nat.one_le_pow _ _ hm
  have h920 : m ^ 9 ≤ m ^ 20 := Nat.pow_le_pow_right hm (by norm_num)
  have a1 : (2 * D * m ^ 5 + 1) ^ 4 ≤ 81 * D ^ 4 * m ^ 20 := by
    have h1 : 2 * D * m ^ 5 + 1 ≤ 3 * D * m ^ 5 := by nlinarith
    calc (2 * D * m ^ 5 + 1) ^ 4 ≤ (3 * D * m ^ 5) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = 81 * D ^ 4 * m ^ 20 := by ring
  have hnat : 5 * (2 * D * m ^ 5 + 1) ^ 4 +
      18 * (M0 * m ^ 4 * Xn) * (2 * D * m ^ 5 * Yn) < 2 * (M0 * m ^ 4) ^ 5 := by
    have e : 18 * (M0 * m ^ 4 * Xn) * (2 * D * m ^ 5 * Yn) =
        36 * D * M0 * Xn * Yn * m ^ 9 := by ring
    rw [e]
    calc 5 * (2 * D * m ^ 5 + 1) ^ 4 + 36 * D * M0 * Xn * Yn * m ^ 9
        ≤ 5 * (81 * D ^ 4 * m ^ 20) + 36 * D * M0 * Xn * Yn * m ^ 20 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ a1) (Nat.mul_le_mul_left _ h920)
      _ = (405 * D ^ 4 + 36 * D * M0 * Xn * Yn) * m ^ 20 := by ring
      _ < 2 * M0 ^ 5 * m ^ 20 := Nat.mul_lt_mul_of_pos_right hconst (by positivity)
      _ = 2 * (M0 * m ^ 4) ^ 5 := by ring
  have hreal : (5 : ℝ) * (((2 * D * m ^ 5 + 1) ^ 4 : ℕ) : ℝ) +
      18 * (((M0 * m ^ 4 : ℕ) : ℝ) * (Xn : ℝ)) * (((2 * D * m ^ 5 : ℕ) : ℝ) * (Yn : ℝ)) <
      2 * (((M0 * m ^ 4 : ℕ) : ℝ)) ^ 5 := by
    exact_mod_cast hnat
  linarith

private theorem gm_core_seq {θ : ℂ} (hθ : Transcendental ℚ θ) {x : Fin 5 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {D : ℕ} (hD : 1 ≤ D) {β : Fin D → ℂ} {b : ℤ[X]} (hb : b ≠ 0)
    (hβ : ∀ q : Fin D → ℤ[X], ∑ i, aeval θ (q i) * β i = 0 → ∀ i, q i = 0)
    {δ h : ℕ} (hgE : ∀ i j, Rep θ β b 1 δ h (Complex.exp (x i * y j))) :
    ∃ c W W' : ℕ, ∀ m : ℕ, 1 ≤ m → ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ c * m ^ 9 ∧
      polyLen P ≤ W ^ (m ^ 9) ∧ ‖aeval θ P‖ * 2 ^ (m ^ 20) ≤ (W' : ℝ) ^ (m ^ 9) := by
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℕ, δ' = max δ b.natDegree := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h' : ℕ, h' = max (max h (polyLen b)) 1 := ⟨_, rfl⟩
  have hbδ : b.natDegree ≤ δ' := by rw [hδ']; exact le_max_right _ _
  have hbh : polyLen b ≤ h' := by rw [hh']; exact (le_max_right _ _).trans (le_max_left _ _)
  have hh1 : 1 ≤ h' := by rw [hh']; exact le_max_right _ _
  have hδδ : δ ≤ δ' := by rw [hδ']; exact le_max_left _ _
  have hhh : h ≤ h' := by rw [hh']; exact (le_max_left _ _).trans (le_max_left _ _)
  have hgE' : ∀ i j, Rep θ β b 1 δ' h' (Complex.exp (x i * y j)) :=
    fun i j => (hgE i j).mono hδδ hhh
  obtain ⟨k0, -⟩ : ∃ k0 : Fin D, True := ⟨⟨0, hD⟩, trivial⟩
  have hβk : β k0 ≠ 0 := beta_ne_zero hβ k0
  obtain ⟨Θn, hΘn⟩ : ∃ Θn : ℕ, Θn = ⌈‖θ‖⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨Xn, hXn⟩ : ∃ Xn : ℕ, Xn = ⌈∑ i, ‖x i‖⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨Yn, hYn⟩ : ∃ Yn : ℕ, Yn = ⌈∑ j, ‖y j‖⌉₊ := ⟨_, rfl⟩
  obtain ⟨ρn, hρn⟩ : ∃ ρn : ℕ, ρn = ⌈(∑ j, ‖β j‖) / ‖β k0‖⌉₊ := ⟨_, rfl⟩
  have hΘ1 : 1 ≤ Θn := by omega
  have hΘ : ‖θ‖ ≤ (Θn : ℝ) := by rw [hΘn]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
  have hX1 : 1 ≤ Xn := by omega
  have hX : ∑ i, ‖x i‖ ≤ (Xn : ℝ) := by
    rw [hXn]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
  have hY : ∑ j, ‖y j‖ ≤ (Yn : ℝ) := by rw [hYn]; exact Nat.le_ceil _
  have hρ : ∑ j, ‖β j‖ ≤ (ρn : ℝ) * ‖β k0‖ := by
    have hpos : 0 < ‖β k0‖ := norm_pos_iff.mpr hβk
    exact (div_le_iff₀ hpos).mp (by rw [hρn]; exact Nat.le_ceil _)
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, M0 = 405 * D ^ 4 + 18 * D * Xn * Yn + 2 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M0 := by omega
  obtain ⟨W, hW⟩ := ebn_gmLenBound hD δ' h' M0
  obtain ⟨W', hW'⟩ := ebn_gmFinalNat hD δ' h' Θn Xn Yn ρn M0
  refine ⟨2 * D * δ' * (40 * D * M0), W, W', fun m hm => ?_⟩
  have hS0 : 1 ≤ m ^ 4 := Nat.one_le_pow _ _ hm
  have hS01 : m ^ 4 ≤ M0 * m ^ 4 := Nat.le_mul_of_pos_left _ hM1
  have htij := gm_tijdeman_ok hD Xn Yn hm
  rw [← hM0] at htij
  obtain ⟨P, hPne, hPdeg, hPlen, hPnorm⟩ := gm_core_step hθ hx hy hD hb hβ hbδ hbh hh1 hgE'
    hΘ1 hΘ hX1 hX hY k0 hρ hS0 hS01 (gm_count_ok hD m _) htij
  refine ⟨P, hPne, ?_, hPlen.trans (hW m hm), ?_⟩
  · calc P.natDegree ≤ 2 * D * δ' * gmParamT (M0 * m ^ 4) (2 * D * m ^ 5) := hPdeg
      _ ≤ 2 * D * δ' * ((40 * D * M0) * m ^ 9) :=
          Nat.mul_le_mul_left _ (gmParamT_le D M0 hm)
      _ = 2 * D * δ' * (40 * D * M0) * m ^ 9 := by ring
  · have hm20 : (m ^ 4) ^ 5 = m ^ 20 := by ring
    rw [hm20] at hPnorm
    exact hPnorm.trans (by exact_mod_cast hW' m hm)

/-- **Waldschmidt's Pure-Exponential Small Transcendence Degree Engine (`gm_trdeg_two_five_four`):**
If `x : Fin 5 → ℂ` and `y : Fin 4 → ℂ` are each `ℚ`-linearly independent, then for no complex
number `α` are the twenty pure exponentials `Complex.exp (x i * y j)` all algebraic over `ℚ⟮α⟯`. -/
theorem gm_trdeg_two_five_four {x : Fin 5 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) (α : ℂ) :
    ¬ ∀ (i : Fin 5) (j : Fin 4), IsAlgebraic ℚ⟮α⟯ (Complex.exp (x i * y j)) := by
  intro hEa
  by_cases hα : Transcendental ℚ α
  · obtain ⟨D, β, b, δ, h, hD, hb, hβ, hrep⟩ :=
      exists_package hα (fun q : Fin 5 × Fin 4 => Complex.exp (x q.1 * y q.2))
        (fun q => hEa q.1 q.2)
    exact gelfond_contradiction hα
      (gm_core_seq hα hx hy hD hb hβ (fun i j => hrep (i, j)))
  · have hαalg : IsAlgebraic ℚ α := not_not.mp hα
    have _ : Algebra.IsAlgebraic ℚ ℚ⟮α⟯ :=
      IntermediateField.isAlgebraic_adjoin_simple hαalg.isIntegral
    have hx2 : LinearIndependent ℚ (fun i : Fin 2 => x (Fin.castLE (by decide) i)) :=
      hx.comp _ (Fin.castLE_injective _)
    have hy3 : LinearIndependent ℚ (fun j : Fin 3 => y (Fin.castLE (by decide) j)) :=
      hy.comp _ (Fin.castLE_injective _)
    obtain ⟨i, j, hij⟩ := PiTower.SixExponentials.t1_4a _ _ hx2 hy3
    exact hij ((hEa _ _).restrictScalars ℚ)

end PureGmFiveFourEngine

/-- The 6-element pure base-2 exponential family `{(2 : ℝ) ^ (logRatio r ^ k) : 1 ≤ k ≤ 6}`. -/
noncomputable def pureTwoRpowLogRatioSixSet (r : ℚ) : Set ℝ :=
  (fun k : ℕ => (2 : ℝ) ^ (logRatio r ^ k)) '' (Finset.Icc 1 6 : Set ℕ)

/-- Explicit 6-element roster identity for `pureTwoRpowLogRatioSixSet r`. -/
theorem pureTwoRpowLogRatioSixSet_eq (r : ℚ) :
    pureTwoRpowLogRatioSixSet r =
      {(2 : ℝ) ^ logRatio r,
       (2 : ℝ) ^ (logRatio r ^ 2),
       (2 : ℝ) ^ (logRatio r ^ 3),
       (2 : ℝ) ^ (logRatio r ^ 4),
       (2 : ℝ) ^ (logRatio r ^ 5),
       (2 : ℝ) ^ (logRatio r ^ 6)} := by
  ext z
  simp only [pureTwoRpowLogRatioSixSet, Set.mem_image, Finset.mem_coe, Finset.mem_Icc,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, ⟨hk1, hk6⟩, rfl⟩
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, ⟨le_rfl, by decide⟩, by simp⟩
    · exact ⟨2, ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨3, ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨4, ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨5, ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨6, ⟨by decide, le_rfl⟩, rfl⟩

/-- The `5`-tuple `![1, θ, θ^2, θ^3, θ^4]` in `ℂ` (`θ = logRatio r`). -/
noncomputable def logRatioX5 (r : ℚ) : Fin 5 → ℂ :=
  fun i => ((logRatio r : ℝ) : ℂ) ^ (i : ℕ)

/-- The `4`-tuple `![log r, log 2, θ * log 2, θ^2 * log 2]` in `ℂ` (`θ = logRatio r`). -/
noncomputable def logRatioY4 (r : ℚ) : Fin 4 → ℂ :=
  ![((Real.log (r : ℝ) : ℝ) : ℂ),
    ((Real.log 2 : ℝ) : ℂ),
    ((logRatio r * Real.log 2 : ℝ) : ℂ),
    ((logRatio r ^ 2 * Real.log 2 : ℝ) : ℂ)]

/-- Uniform factorization `logRatioY4 r j = θ^j * log r` for `r > 1`. -/
theorem logRatioY4_eq_pow_mul_log {r : ℚ} (hr : 1 < r) (j : Fin 4) :
    logRatioY4 r j = ((logRatio r : ℝ) : ℂ) ^ (j : ℕ) * ((Real.log (r : ℝ) : ℝ) : ℂ) := by
  have hmul := logRatio_mul_log hr
  fin_cases j
  · change ((Real.log (r : ℝ) : ℝ) : ℂ) =
        ((logRatio r : ℝ) : ℂ) ^ (0 : ℕ) * ((Real.log (r : ℝ) : ℝ) : ℂ)
    simp
  · change ((Real.log 2 : ℝ) : ℂ) =
        ((logRatio r : ℝ) : ℂ) ^ (1 : ℕ) * ((Real.log (r : ℝ) : ℝ) : ℂ)
    rw [pow_one, ← Complex.ofReal_mul, hmul]
  · change ((logRatio r * Real.log 2 : ℝ) : ℂ) =
        ((logRatio r : ℝ) : ℂ) ^ (2 : ℕ) * ((Real.log (r : ℝ) : ℝ) : ℂ)
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    calc logRatio r * Real.log 2
        = logRatio r * (logRatio r * Real.log (r : ℝ)) := by rw [hmul]
      _ = logRatio r ^ 2 * Real.log (r : ℝ) := by ring
  · change ((logRatio r ^ 2 * Real.log 2 : ℝ) : ℂ) =
        ((logRatio r : ℝ) : ℂ) ^ (3 : ℕ) * ((Real.log (r : ℝ) : ℝ) : ℂ)
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    calc logRatio r ^ 2 * Real.log 2
        = logRatio r ^ 2 * (logRatio r * Real.log (r : ℝ)) := by rw [hmul]
      _ = logRatio r ^ 3 * Real.log (r : ℝ) := by ring

/-- Unconditional `ℚ`-linear independence of `logRatioX5 r` for non-integer `r > 1`. -/
theorem linearIndependent_logRatioX5 {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    LinearIndependent ℚ (logRatioX5 r) :=
  PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
    (transcendental_logRatio_C hr hden) 5

/-- Unconditional `ℚ`-linear independence of `logRatioY4 r` for non-integer `r > 1`. -/
theorem linearIndependent_logRatioY4 {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    LinearIndependent ℚ (logRatioY4 r) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlogr_ne : ((Real.log (r : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos hrR).ne'
  have h4 := PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
    (transcendental_logRatio_C hr hden) 4
  rw [Fintype.linearIndependent_iff] at h4 ⊢
  intro c hc
  apply h4 c
  have hfac : (∑ j : Fin 4, c j • ((logRatio r : ℝ) : ℂ) ^ (j : ℕ)) *
      ((Real.log (r : ℝ) : ℝ) : ℂ) = 0 := by
    rw [Finset.sum_mul, ← hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, logRatioY4_eq_pow_mul_log hr j]
  exact (mul_eq_zero.mp hfac).resolve_right hlogr_ne

/-- Product identity `logRatioX5 r i * logRatioY4 r j = θ^(i + j) * log r` for `r > 1`. -/
private theorem logRatioX5_mul_logRatioY4 {r : ℚ} (hr : 1 < r) (i : Fin 5) (j : Fin 4) :
    logRatioX5 r i * logRatioY4 r j =
      ((logRatio r ^ ((i : ℕ) + (j : ℕ)) * Real.log (r : ℝ) : ℝ) : ℂ) := by
  rw [logRatioY4_eq_pow_mul_log hr j]
  unfold logRatioX5
  rw [← mul_assoc, ← pow_add, ← Complex.ofReal_pow, ← Complex.ofReal_mul]

/-- Over every simple extension `ℚ⟮α⟯` (`α : ℂ`), at least one of the 6 pure real values
`{(2 : ℝ) ^ (logRatio r ^ k) : 1 ≤ k ≤ 6}` is transcendental over `ℚ⟮α⟯`
(because `m = 0` yields `r ∈ ℚ` and `m = 1` yields `2 ∈ ℚ`, both algebraic over `ℚ⟮α⟯`). -/
theorem exists_transcendental_over_simple_adjoin_two_rpow_logRatio_six
    {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) (α : ℂ) :
    ∃ k ∈ Finset.Icc 1 6,
      Transcendental ℚ⟮α⟯ (((2 : ℝ) ^ (logRatio r ^ k) : ℝ) : ℂ) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hmul := logRatio_mul_log hr
  by_contra hcon
  push Not at hcon
  refine gm_trdeg_two_five_four (linearIndependent_logRatioX5 hr hden)
    (linearIndependent_logRatioY4 hr hden) α (fun i j => ?_)
  rw [logRatioX5_mul_logRatioY4 hr i j]
  set m : ℕ := (i : ℕ) + (j : ℕ)
  have hm_le : m ≤ 7 := by
    have hi := i.isLt
    have hj := j.isLt
    omega
  rcases m with _ | m'
  · -- `m = 0`: `exp (log r) = r ∈ ℚ ⊆ ℚ⟮α⟯`
    have hval : Complex.exp (((logRatio r ^ 0 * Real.log (r : ℝ) : ℝ) : ℂ)) =
        algebraMap ℚ⟮α⟯ ℂ (algebraMap ℚ ℚ⟮α⟯ r) := by
      rw [pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log hr0]
      simp
    rw [hval]
    exact isAlgebraic_algebraMap _
  · rcases m' with _ | k'
    · -- `m = 1`: `exp (θ * log r) = exp (log 2) = 2 ∈ ℚ ⊆ ℚ⟮α⟯`
      have hval : Complex.exp (((logRatio r ^ 1 * Real.log (r : ℝ) : ℝ) : ℂ)) =
          algebraMap ℚ⟮α⟯ ℂ (algebraMap ℚ ℚ⟮α⟯ (2 : ℚ)) := by
        rw [pow_one, hmul, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        simp only [map_ofNat, Complex.ofReal_ofNat]
      rw [hval]
      exact isAlgebraic_algebraMap _
    · -- `m = k' + 2 = (k' + 1) + 1`: `exp (θ^(k'+2) * log r) = 2 ^ (θ^(k'+1))` with `1 ≤ k'+1 ≤ 6`
      have hk_mem : k' + 1 ∈ Finset.Icc 1 6 := by
        rw [Finset.mem_Icc]
        omega
      have harg : logRatio r ^ (k' + 1 + 1) * Real.log (r : ℝ) =
          Real.log 2 * logRatio r ^ (k' + 1) := by
        calc logRatio r ^ (k' + 1 + 1) * Real.log (r : ℝ)
            = logRatio r ^ (k' + 1) * (logRatio r * Real.log (r : ℝ)) := by ring
          _ = Real.log 2 * logRatio r ^ (k' + 1) := by rw [hmul, mul_comm]
      rw [harg, cexp_logTwo_mul_eq_two_rpow]
      exact not_not.mp (hcon (k' + 1) hk_mem)

/-- **Unconditional Algebraic Independence Pair inside `{2^θ, 2^(θ^2), ..., 2^(θ^6)}`:**
For every non-integer rational `r > 1`, there exist two distinct indices `1 ≤ j < k ≤ 6` such that
`![(2 : ℝ) ^ (logRatio r ^ j), (2 : ℝ) ^ (logRatio r ^ k)]` is algebraically independent over `ℚ`. -/
theorem exists_algebraicIndependent_pair_two_rpow_logRatio_six
    {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    ∃ j ∈ Finset.Icc 1 6, ∃ k ∈ Finset.Icc 1 6,
      j < k ∧
      AlgebraicIndependent ℚ ![(2 : ℝ) ^ (logRatio r ^ j), (2 : ℝ) ^ (logRatio r ^ k)] ∧
      Transcendental ℚ ((2 : ℝ) ^ (logRatio r ^ j)) ∧
      Transcendental ℚ ((2 : ℝ) ^ (logRatio r ^ k)) := by
  obtain ⟨k₀, hk₀, htr₀⟩ :=
    exists_transcendental_over_simple_adjoin_two_rpow_logRatio_six hr hden 0
  have htr₀_Q : Transcendental ℚ (((2 : ℝ) ^ (logRatio r ^ k₀) : ℝ) : ℂ) :=
    Transcendental.of_tower_top ℚ htr₀
  obtain ⟨k₁, hk₁, htr₁⟩ :=
    exists_transcendental_over_simple_adjoin_two_rpow_logRatio_six hr hden
      (((2 : ℝ) ^ (logRatio r ^ k₀) : ℝ) : ℂ)
  have hindC := PiTower.PiTowerTrdegTwo.algebraicIndependent_pair_of_transcendental htr₀_Q htr₁
  let ιR : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hinj : Function.Injective ιR := Complex.ofReal_injective
  have hindR : AlgebraicIndependent ℚ
      ![(2 : ℝ) ^ (logRatio r ^ k₀), (2 : ℝ) ^ (logRatio r ^ k₁)] := by
    rw [← AlgHom.algebraicIndependent_iff ιR hinj]
    convert hindC using 1
    funext idx
    fin_cases idx <;> rfl
  have hne : k₀ ≠ k₁ := by
    intro heq
    subst heq
    let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 - MvPolynomial.X 1
    have hP0 : MvPolynomial.aeval
        ![(2 : ℝ) ^ (logRatio r ^ k₀), (2 : ℝ) ^ (logRatio r ^ k₀)] P = 0 := by
      simp [P]
    have hPz := (algebraicIndependent_iff.mp hindR) P hP0
    have hc := congrArg (fun q : MvPolynomial (Fin 2) ℚ => q.coeff (Finsupp.single 0 1)) hPz
    have h10 : Finsupp.single (1 : Fin 2) (1 : ℕ) ≠ Finsupp.single 0 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
    simp [P, MvPolynomial.coeff_X, h10] at hc
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨k₀, hk₀, k₁, hk₁, hlt, hindR,
      hindR.transcendental 0, hindR.transcendental 1⟩
  · have hind_swap : AlgebraicIndependent ℚ
        ![(2 : ℝ) ^ (logRatio r ^ k₁), (2 : ℝ) ^ (logRatio r ^ k₀)] := by
      let swap : Fin 2 → Fin 2 := ![1, 0]
      have hswap : Function.Injective swap := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> first | rfl | simp [swap] at hab
      convert hindR.comp swap hswap using 1
      funext idx
      fin_cases idx <;> rfl
    exact ⟨k₁, hk₁, k₀, hk₀, hgt, hind_swap,
      hind_swap.transcendental 0, hind_swap.transcendental 1⟩

/-- **Goal 2B (`two_le_trdeg_pure_two_rpow_logRatio_six`):**
For every non-integer rational `r > 1`, both the `ℚ`-subalgebra and the `ℚ`-subfield generated by
the 6-element pure set `pureTwoRpowLogRatioSixSet r = {2^θ, 2^(θ^2), ..., 2^(θ^6)}`
(`θ := logRatio r = log 2 / log r`) unconditionally have transcendence degree at least `2`. -/
theorem two_le_trdeg_pure_two_rpow_logRatio_six {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (Algebra.adjoin ℚ (pureTwoRpowLogRatioSixSet r)) ∧
      (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (pureTwoRpowLogRatioSixSet r)) := by
  obtain ⟨j, hj, k, hk, _, hind, _, _⟩ :=
    exists_algebraicIndependent_pair_two_rpow_logRatio_six hr hden
  have hmj : (2 : ℝ) ^ (logRatio r ^ j) ∈ pureTwoRpowLogRatioSixSet r := ⟨j, hj, rfl⟩
  have hmk : (2 : ℝ) ^ (logRatio r ^ k) ∈ pureTwoRpowLogRatioSixSet r := ⟨k, hk, rfl⟩
  exact ⟨PiTower.PiTowerTrdegTwo.two_le_trdeg_adjoin_of_pair hmj hmk hind,
    PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair hmj hmk hind⟩

/-- The 6-element pure height-3 power set `{(2 : ℝ) ^ ((^3 r) ^ k) : 1 ≤ k ≤ 6}`. -/
noncomputable def pureTwoRpowTet3SixSet (r : ℝ) : Set ℝ :=
  (fun k : ℕ => (2 : ℝ) ^ (PiTower.tetration r 3 ^ k)) '' (Finset.Icc 1 6 : Set ℕ)

/-- **Goal 2B Specialization under `^4 r = 2` (`tet4_eq_two_implies_two_le_trdeg_pure_two_rpow_tet3_six`):**
For every non-integer rational `r > 1` with `PiTower.tetration (r : ℝ) 4 = 2`, the 6-element pure
set `pureTwoRpowTet3SixSet (r : ℝ) = {2^(^3 r), 2^((^3 r)^2), ..., 2^((^3 r)^6)}` (which equals
`{r^((^3 r)^2), ..., r^((^3 r)^7)}`) has transcendence degree at least `2` over `ℚ`, and contains
an algebraically independent pair. -/
theorem tet4_eq_two_implies_two_le_trdeg_pure_two_rpow_tet3_six {r : ℚ} (hr : 1 < r)
    (hden : r.den ≠ 1) (h4 : PiTower.tetration (r : ℝ) 4 = 2) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (Algebra.adjoin ℚ (pureTwoRpowTet3SixSet (r : ℝ))) ∧
      (2 : Cardinal) ≤
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (pureTwoRpowTet3SixSet (r : ℝ))) ∧
      (∃ j ∈ Finset.Icc 1 6, ∃ k ∈ Finset.Icc 1 6,
        j < k ∧
        AlgebraicIndependent ℚ
          ![(2 : ℝ) ^ (PiTower.tetration (r : ℝ) 3 ^ j),
            (2 : ℝ) ^ (PiTower.tetration (r : ℝ) 3 ^ k)]) := by
  have htet3 : PiTower.tetration (r : ℝ) 3 = logRatio r :=
    (tet4_eq_two_iff_tet3_eq_logRatio hr).mp h4
  have hset : pureTwoRpowTet3SixSet (r : ℝ) = pureTwoRpowLogRatioSixSet r := by
    unfold pureTwoRpowTet3SixSet pureTwoRpowLogRatioSixSet
    rw [htet3]
  obtain ⟨htrA, htrF⟩ := two_le_trdeg_pure_two_rpow_logRatio_six hr hden
  obtain ⟨j, hj, k, hk, hjk, hind, _, _⟩ :=
    exists_algebraicIndependent_pair_two_rpow_logRatio_six hr hden
  rw [← hset] at htrA htrF
  refine ⟨htrA, htrF, j, hj, k, hk, hjk, ?_⟩
  rwa [htet3]

/-! ## Section 3: Exact Classical Conjecture Lock-1 Barrier for `t_2` (`n = 3` Minimality) -/

/-- Zero-defect Schanuel up to tuple size `k` in an abstract exponential field `(K, E)`:
for every `n ≤ k` and every `ℚ`-linearly independent `n`-tuple `lam : Fin n → K`,
`n ≤ trdeg_ℚ ℚ(lam ∪ E(lam))`. -/
def ExpFieldSchanuelLe (K : Type) [Field K] [CharZero K] (E : K → Kˣ) (k : ℕ) : Prop :=
  ∀ (n : ℕ), n ≤ k → ∀ (lam : Fin n → K), LinearIndependent ℚ lam →
    (n : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K))))

/-- Monotonicity of `ExpFieldSchanuelLe K E k` in the rank bound `k`. -/
theorem expFieldSchanuelLe_antitone {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    {m k : ℕ} (hmk : m ≤ k) (h : ExpFieldSchanuelLe K E k) : ExpFieldSchanuelLe K E m :=
  fun n hnm => h n (hnm.trans hmk)

/-- **Abstract Rank-3 Schanuel Refutation of `^4_E r = 2` (`expFieldSchanuelLe_three_refutes_tet4_two`):**
In ANY characteristic-zero exponential field `(K, E)` with `E 0 = 1`, `ExpFieldSchanuelLe K E 3`
alone refutes the height-4 rational-tower equation `E lam = r`, `E (β * lam) = γ`, `E (γ * lam) = 2`
for every rational `r > 1` and algebraic irrational `β` (`IsAlgebraic ℚ β`, `¬ ∃ q : ℚ, (q : K) = β`). -/
theorem expFieldSchanuelLe_three_refutes_tet4_two
    {K : Type} [Field K] [CharZero K] {E : K → Kˣ} (h0 : E 0 = 1)
    {r : ℚ} (hr : 1 < r) {lam β γ : K}
    (hElam : ((E lam : Kˣ) : K) = (r : K))
    (hβ_alg : IsAlgebraic ℚ β)
    (hβ_irr : ¬ ∃ q : ℚ, (q : K) = β)
    (hEβ : ((E (β * lam) : Kˣ) : K) = γ)
    (hEγ : ((E (γ * lam) : Kˣ) : K) = (2 : K)) :
    ¬ ExpFieldSchanuelLe K E 3 := by
  intro hS3
  have hS2 : ExpFieldSchanuelLe K E 2 := expFieldSchanuelLe_antitone (by decide : 2 ≤ 3) hS3
  have hlam_ne : lam ≠ 0 := by
    rintro rfl
    rw [h0, Units.val_one] at hElam
    have hr1 : r = 1 := by exact_mod_cast hElam.symm
    linarith
  -- Step 1: `![lam, β * lam]` is `ℚ`-linearly independent, so `ExpFieldSchanuelLe K E 2` forces `Transcendental ℚ γ`.
  let u2 : Fin 2 → K := ![lam, β * lam]
  have hli2 : LinearIndependent ℚ u2 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : ((c 0 : K) + (c 1 : K) * β) * lam = 0 := by
      have h1 : (c 0 : K) * lam + (c 1 : K) * (β * lam) = 0 := by
        simpa [u2, Fin.sum_univ_two, Rat.smul_def] using hc
      linear_combination h1
    have hlin : (c 0 : K) + (c 1 : K) * β = 0 := (mul_eq_zero.mp hsum).resolve_right hlam_ne
    have hc1 : c 1 = 0 := by
      by_contra hne
      apply hβ_irr
      refine ⟨-(c 0 / c 1), ?_⟩
      have hc1K : (c 1 : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
      push_cast
      field_simp [hc1K]
      linear_combination -hlin
    have hc0 : c 0 = 0 := by
      rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hlin
      exact Rat.cast_eq_zero.mp hlin
    intro idx; fin_cases idx
    · exact hc0
    · exact hc1
  have hγ_tr : Transcendental ℚ γ := by
    intro hγ_alg
    let g1 : Fin 1 → K := ![lam]
    let G1 : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g1)
    have hlam_G1 : lam ∈ G1 := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have hmem1 : ∀ z ∈ G1, IsAlgebraic ↥G1 z := fun z hz =>
      isAlgebraic_algebraMap (R := ↥G1) (A := K) ⟨z, hz⟩
    have halg2 : ∀ x ∈ Set.range u2 ∪ Set.range (fun i => ((E (u2 i) : Kˣ) : K)),
        IsAlgebraic ↥G1 x := by
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i
        · exact hmem1 _ hlam_G1
        · exact (hβ_alg.tower_top ↥G1).mul (hmem1 _ hlam_G1)
      · fin_cases i
        · change IsAlgebraic ↥G1 ((E lam : Kˣ) : K)
          rw [hElam]; exact hmem1 _ (SubfieldClass.ratCast_mem G1 r)
        · change IsAlgebraic ↥G1 ((E (β * lam) : Kˣ) : K)
          rw [hEβ]; exact hγ_alg.tower_top ↥G1
    have hcard1 : #(Set.range g1) ≤ ((1 : ℕ) : Cardinal) := by
      simp
    have h2_le := (hS2 2 le_rfl u2 hli2).trans
      ((trdeg_adjoin_le_of_forall_isAlgebraic G1 halg2).trans
        ((PiTower.ExponentialFieldBarrier.trdeg_adjoin_le_card (K := ℚ) (E := K)
          (Set.range g1)).trans hcard1))
    have hbad : (2 : ℕ) ≤ 1 := by exact_mod_cast h2_le
    omega
  -- Step 2: `Transcendental ℚ γ` forces `![lam, β * lam, γ * lam]` to be `ℚ`-linearly independent.
  let u3 : Fin 3 → K := ![lam, β * lam, γ * lam]
  have hli3 : LinearIndependent ℚ u3 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : ((c 0 : K) + (c 1 : K) * β + (c 2 : K) * γ) * lam = 0 := by
      have h1 : (c 0 : K) * lam + (c 1 : K) * (β * lam) + (c 2 : K) * (γ * lam) = 0 := by
        simpa [u3, Fin.sum_univ_three, Rat.smul_def, add_assoc] using hc
      linear_combination h1
    have hlin : (c 0 : K) + (c 1 : K) * β + (c 2 : K) * γ = 0 :=
      (mul_eq_zero.mp hsum).resolve_right hlam_ne
    have hc2 : c 2 = 0 := by
      by_contra hne
      apply hγ_tr
      have hc2K : (c 2 : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
      have hγ_eq : γ = -(((c 0 : K) + (c 1 : K) * β) * (c 2 : K)⁻¹) := by
        field_simp [hc2K]
        linear_combination hlin
      rw [hγ_eq]
      have ha0 : IsAlgebraic ℚ (c 0 : K) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (c 0))
      have ha1 : IsAlgebraic ℚ (c 1 : K) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (c 1))
      have ha2 : IsAlgebraic ℚ (c 2 : K) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (c 2))
      exact ((ha0.add (ha1.mul hβ_alg)).mul ha2.inv).neg
    rw [hc2, Rat.cast_zero, zero_mul, add_zero] at hlin
    have hc1 : c 1 = 0 := by
      by_contra hne
      apply hβ_irr
      refine ⟨-(c 0 / c 1), ?_⟩
      have hc1K : (c 1 : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
      push_cast
      field_simp [hc1K]
      linear_combination -hlin
    have hc0 : c 0 = 0 := by
      rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hlin
      exact Rat.cast_eq_zero.mp hlin
    intro idx; fin_cases idx
    · exact hc0
    · exact hc1
    · exact hc2
  -- Step 3: All 6 elements of `u3 ∪ E(u3)` are algebraic over `ℚ(lam, γ)`, so `trdeg ≤ 2 < 3`.
  let g2 : Fin 2 → K := ![lam, γ]
  let G2 : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g2)
  have hlam_G2 : lam ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hγ_G2 : γ ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hmem2 : ∀ z ∈ G2, IsAlgebraic ↥G2 z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G2) (A := K) ⟨z, hz⟩
  have halg3 : ∀ x ∈ Set.range u3 ∪ Set.range (fun i => ((E (u3 i) : Kˣ) : K)),
      IsAlgebraic ↥G2 x := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hmem2 _ hlam_G2
      · exact (hβ_alg.tower_top ↥G2).mul (hmem2 _ hlam_G2)
      · exact hmem2 _ (G2.mul_mem hγ_G2 hlam_G2)
    · fin_cases i
      · change IsAlgebraic ↥G2 ((E lam : Kˣ) : K)
        rw [hElam]; exact hmem2 _ (SubfieldClass.ratCast_mem G2 r)
      · change IsAlgebraic ↥G2 ((E (β * lam) : Kˣ) : K)
        rw [hEβ]; exact hmem2 _ hγ_G2
      · change IsAlgebraic ↥G2 ((E (γ * lam) : Kˣ) : K)
        rw [hEγ]; exact hmem2 _ (G2.natCast_mem 2)
  have hcard2 : #(Set.range g2) ≤ ((2 : ℕ) : Cardinal) := by
    simpa using (Cardinal.mk_range_le (f := g2))
  have h3_le := (hS3 3 le_rfl u3 hli3).trans
    ((trdeg_adjoin_le_of_forall_isAlgebraic G2 halg3).trans
      ((PiTower.ExponentialFieldBarrier.trdeg_adjoin_le_card (K := ℚ) (E := K)
        (Set.range g2)).trans hcard2))
  have hbad : (3 : ℕ) ≤ 2 := by exact_mod_cast h3_le
  omega

/-- **Goal 3A (Uniform Classical Conjecture Lock-1 Barrier for `^4_E r = 2`):**
For every rational `r > 1` with `r.den ≠ 1`, there exists a countable algebraically closed
characteristic-zero exponential field `(K, E)` with surjective `E`, cyclic kernel `τ ℤ`, and
`^4_E r = 2` (`E lam = r`, `E (r * lam) = β`, `E (β * lam) = γ`, `E (γ * lam) = 2`, with `β`
algebraic irrational and `γ` transcendental) that **simultaneously** satisfies:
- `ExpFieldSchanuelLe K E 2` (zero-defect Schanuel on all `n ≤ 2` tuples),
- `SatisfiesStrongFourExpFull K E ∧ SatisfiesStrongFourExp K E`,
- `SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧ SatisfiesSixExp K E`,
- `SatisfiesAIL K E ∧ SatisfiesGelfondSchneider K E ∧ SatisfiesBaker K E ∧ SatisfiesHermiteLindemann K E`,
- `SatisfiesLWOverQBar K E ∧ SatisfiesLW K E`,
- `SatisfiesSchanuelDefectSubspace K E 1 ∧ SatisfiesSchanuelDefect K E 1`,
while violating `ExpFieldSchanuelLe K E 3` and `SatisfiesSchanuelDefectSubspace K E 0`. -/
theorem classical_conjectures_lock1_barrier_tet4_two_uniform
    (r : ℚ) (hr : 1 < r) (hden : r.den ≠ 1) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      Transcendental ℚ τ ∧ IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧ Transcendental ℚ γ ∧
      ((E lam : Kˣ) : K) = (r : K) ∧ ((E ((r : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (2 : K) ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      ExpFieldSchanuelLe K E 2 ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesStrongFourExp K E ∧
      SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
      SatisfiesAIL K E ∧ SatisfiesGelfondSchneider K E ∧
      SatisfiesBaker K E ∧ SatisfiesHermiteLindemann K E ∧
      SatisfiesLWOverQBar K E ∧ SatisfiesLW K E ∧
      SatisfiesSchanuelDefectSubspace K E 1 ∧ SatisfiesSchanuelDefect K E 1 ∧
      ¬ ExpFieldSchanuelLe K E 3 ∧ ¬ SatisfiesSchanuelDefectSubspace K E 0 := by
  have hnint : ¬ ∃ m : ℤ, r = (m : ℚ) := (rat_den_ne_one_iff_not_int r).mp hden
  obtain ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, h0, hadd, hsurj, hτ, hβ, hβirr, hγ,
    hE1, hE2, hE3, hE4, hker, hS4F, hS4, h4, h5, h6, hLWQ, hLW, hAIL, hT1, hT0, hUp2⟩ :=
    lock1_strongFourExp_insufficient_for_tet4_rat r hr hnint 2 le_rfl
  obtain ⟨_, hHL, hGS, hBaker, _, _, _⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  have hSle2 : ExpFieldSchanuelLe K E 2 := hUp2
  have hSub1 : SatisfiesSchanuelDefectSubspace K E 1 :=
    satisfiesSchanuelDefectSubspace_of_satisfiesSchanuelDefect hT1
  have hE4_two : ((E (γ * lam) : Kˣ) : K) = (2 : K) := by simpa using hE4
  have hnot_Sle3 : ¬ ExpFieldSchanuelLe K E 3 :=
    expFieldSchanuelLe_three_refutes_tet4_two h0 hr hE1 hβ hβirr hE3 hE4_two
  have hnot_Sub0 : ¬ SatisfiesSchanuelDefectSubspace K E 0 := fun hSub0 =>
    hT0 (satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd hSub0)
  exact ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ,
    h0, hadd, hsurj, hτ, hβ, hβirr, hγ, hE1, hE2, hE3, hE4_two, hker,
    hSle2, hS4F, hS4, h4, h5, h6, hAIL, hGS, hBaker, hHL, hLWQ, hLW,
    hSub1, hT1, hnot_Sle3, hnot_Sub0⟩

private theorem rat_div_nat_props_of_coprime {a b : ℕ} (hb : 0 < b) (hba : b < a)
    (h23 : 2 * a < 3 * b) (hcop : Nat.Coprime a b) :
    ∃ r0 : ℚ, 1 < r0 ∧ r0 < 3 / 2 ∧ r0.den = b := by
  have ha : 0 < a := lt_trans hb hba
  have hbQ : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  let r0 : ℚ := (a : ℚ) / (b : ℚ)
  have hr1 : 1 < r0 := (one_lt_div hbQ).mpr (Nat.cast_lt.mpr hba)
  have hr32 : r0 < 3 / 2 := by
    rw [div_lt_div_iff₀ hbQ (by norm_num : (0 : ℚ) < 2)]
    have hQ : (2 : ℚ) * (a : ℚ) < (3 : ℚ) * (b : ℚ) := by exact_mod_cast h23
    linarith
  have hr0_pos : 0 < r0 := lt_trans zero_lt_one hr1
  have hnum_pos : 0 < r0.num := Rat.num_pos.mpr hr0_pos
  have hmul : r0.num * (b : ℤ) = (a : ℤ) * (r0.den : ℤ) := by
    have h1 : r0 * (b : ℚ) = (a : ℚ) := div_mul_cancel₀ _ hbQ.ne'
    have h2 : (r0 * (r0.den : ℚ)) * (b : ℚ) = (a : ℚ) * (r0.den : ℚ) := by
      calc (r0 * (r0.den : ℚ)) * (b : ℚ) = (r0 * (b : ℚ)) * (r0.den : ℚ) := by ring
        _ = (a : ℚ) * (r0.den : ℚ) := by rw [h1]
    rw [Rat.mul_den_eq_num] at h2
    exact_mod_cast h2
  have hmul_nat : r0.num.toNat * b = a * r0.den := by
    have h := congrArg Int.natAbs hmul
    have habs : r0.num.natAbs = r0.num.toNat := by omega
    simpa [Int.natAbs_mul, habs] using h
  have hcop_r : Nat.Coprime r0.num.toNat r0.den := by
    have habs : r0.num.natAbs = r0.num.toNat := by omega
    rw [← habs]; exact r0.reduced
  have hdvd1 : r0.den ∣ b := hcop_r.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩
  have hdvd2 : b ∣ r0.den := hcop.symm.dvd_of_dvd_mul_left ⟨r0.num.toNat, by linarith⟩
  exact ⟨r0, hr1, hr32, Nat.dvd_antisymm hdvd1 hdvd2⟩

/-- **Goal 3B (Exact Schanuel Rank-3 Minimality for `t_2` on `r ∈ (1, 3/2)`):**
1. **Lock-1 Consistency up to `n = 2`:** Every rational `r ∈ (1, 3/2)` has `r.den ≠ 1` (and there
   exist rationals `r ∈ (1, 3/2)` inside the certified two-trillion Farey window around `t_2`)
   for which an algebraically closed exponential field `(K, E)` realizes `^4_E r = 2` together with
   `ExpFieldSchanuelLe K E 2`, `SatisfiesStrongFourExpFull K E`, `4E`, `5E`, `6E`, `AIL`, `GS`,
   `Baker`, `HL`, `LW`, and `SatisfiesSchanuelDefectSubspace K E 1`.
2. **Exact Sharpness at `n = 3`:** In every exponential field `(K, E)`, `ExpFieldSchanuelLe K E 3`
   refutes `^4_E r = 2`; and on `(ℝ, exp)`, `RealSchanuelProp 3` (or `RealSchanuelAt` at the single
   height-3 3-tuple of `superRoot4 2`) implies `Irrational (superRoot4 2)`. -/
theorem schanuel_rank_three_exact_minimality_for_t2 :
    (∀ r : ℚ, 1 < r → r < 3 / 2 →
      r.den ≠ 1 ∧
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
        (E : K → Kˣ) (τ lam β γ : K),
        E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
        IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧ Transcendental ℚ γ ∧
        ((E lam : Kˣ) : K) = (r : K) ∧ ((E ((r : K) * lam) : Kˣ) : K) = β ∧
        ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (2 : K) ∧
        ExpFieldSchanuelLe K E 2 ∧
        SatisfiesStrongFourExpFull K E ∧ SatisfiesFourExp K E ∧
        SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
        SatisfiesAIL K E ∧ SatisfiesGelfondSchneider K E ∧ SatisfiesBaker K E ∧
        SatisfiesSchanuelDefectSubspace K E 1 ∧
        ¬ ExpFieldSchanuelLe K E 3) ∧
    (∃ r : ℚ, 1 < r ∧ r < 3 / 2 ∧ r.den ≠ 1 ∧ 2406306770200 ≤ r.den ∧
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
        (E : K → Kˣ) (lam β γ : K),
        E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
        ((E lam : Kˣ) : K) = (r : K) ∧ ((E ((r : K) * lam) : Kˣ) : K) = β ∧
        ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (2 : K) ∧
        ExpFieldSchanuelLe K E 2 ∧ SatisfiesStrongFourExpFull K E ∧
        SatisfiesSchanuelDefectSubspace K E 1) ∧
    (RealSchanuelProp 3 → Irrational (superRoot4 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr1 hr32
    have hden : r.den ≠ 1 :=
      rat_den_ne_one_of_one_lt_lt_two hr1 (lt_trans hr32 (by norm_num : (3 / 2 : ℚ) < 2))
    obtain ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ,
      h0, hadd, hsurj, _, hβ, hβirr, hγ, hE1, hE2, hE3, hE4, _,
      hSle2, hS4F, _, h4, h5, h6, hAIL, hGS, hBaker, _, _, _, hSub1, _, hnot3, _⟩ :=
      classical_conjectures_lock1_barrier_tet4_two_uniform r hr1 hden
    exact ⟨hden, K, i1, i2, i3, i4, E, τ, lam, β, γ,
      h0, hadd, hsurj, hβ, hβirr, hγ, hE1, hE2, hE3, hE4,
      hSle2, hS4F, h4, h5, h6, hAIL, hGS, hBaker, hSub1, hnot3⟩
  · -- Concrete large-denominator rational `r0 = 5497558138881 / 2^42 ∈ (1, 3/2)` (`r0.den = 2^42 ≥ 2.4 × 10^12`)
    have hcop : Nat.Coprime 5497558138881 4398046511104 := by
      rw [show (4398046511104 : ℕ) = 2 ^ 42 by norm_num]
      exact (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (by norm_num : ¬ 2 ∣ 5497558138881)).pow_left 42).symm
    obtain ⟨r0, hr1, hr32, hden_eq⟩ := rat_div_nat_props_of_coprime
      (a := 5497558138881) (b := 4398046511104) (by norm_num) (by norm_num) (by norm_num) hcop
    have hden_ge : 2406306770200 ≤ r0.den := by rw [hden_eq]; norm_num
    have hden_ne1 : r0.den ≠ 1 := by rw [hden_eq]; norm_num
    obtain ⟨K, i1, i2, i3, _, E, _, lam, β, γ,
      h0, hadd, _, _, _, _, _, hE1, hE2, hE3, hE4, _,
      hSle2, hS4F, _, _, _, _, _, _, _, _, _, _, hSub1, _, _, _⟩ :=
      classical_conjectures_lock1_barrier_tet4_two_uniform r0 hr1 hden_ne1
    exact ⟨r0, hr1, hr32, hden_ne1, hden_ge,
      K, i1, i2, i3, E, lam, β, γ, h0, hadd, hE1, hE2, hE3, hE4, hSle2, hS4F, hSub1⟩
  · exact realSchanuel3_implies_irrational_superRoot4_two

/-! ## Section 4: O3 Controls (`r = 2` Degenerate Collapse & True Real Super-Root `t_2` Duality) -/

/-- **Goal 4A (`o3_control_r_eq_two_collapses_rational`):**
At integer `r = 2` (`(2 : ℚ).den = 1`), `logRatio 2 = 1`, `2 ^ logRatio 2 = 2`,
`2 ^ (logRatio 2 ^ 2) = 2`, `2 ^ (2 ^ 2) = 16`, and `pureTwoRpowLogRatioSixSet 2 = {2}` has
`trdeg_ℚ = 0`, confirming that `r.den ≠ 1` is strictly required in Sections 1 and 2. -/
theorem o3_control_r_eq_two_collapses_rational :
    (2 : ℚ).den = 1 ∧
      logRatio 2 = 1 ∧
      (2 : ℝ) ^ logRatio 2 = 2 ∧
      (2 : ℝ) ^ (logRatio 2 ^ 2) = 2 ∧
      ¬ (Transcendental ℚ ((2 : ℝ) ^ logRatio 2) ∨
          Transcendental ℚ ((2 : ℝ) ^ (logRatio 2 ^ 2))) ∧
      (2 : ℝ) ^ (((2 : ℚ) : ℝ) ^ ((2 : ℚ) : ℝ)) = 16 ∧
      ¬ Transcendental ℚ ((2 : ℝ) ^ (((2 : ℚ) : ℝ) ^ ((2 : ℚ) : ℝ))) ∧
      pureTwoRpowLogRatioSixSet 2 = {(2 : ℝ)} ∧
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (pureTwoRpowLogRatioSixSet 2)) = 0 ∧
      ¬ (2 : Cardinal) ≤
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (pureTwoRpowLogRatioSixSet 2)) := by
  have hden : (2 : ℚ).den = 1 := rfl
  have hθ : logRatio 2 = 1 := by
    unfold logRatio
    simp only [Rat.cast_ofNat]
    exact div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have h2θ : (2 : ℝ) ^ logRatio 2 = 2 := by rw [hθ, Real.rpow_one]
  have h2θ2 : (2 : ℝ) ^ (logRatio 2 ^ 2) = 2 := by rw [hθ, one_pow, Real.rpow_one]
  have hnot_pair : ¬ (Transcendental ℚ ((2 : ℝ) ^ logRatio 2) ∨
      Transcendental ℚ ((2 : ℝ) ^ (logRatio 2 ^ 2))) := by
    rw [h2θ, h2θ2, or_self]
    intro htr
    exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))
  have h16 : (2 : ℝ) ^ (((2 : ℚ) : ℝ) ^ ((2 : ℚ) : ℝ)) = 16 := by norm_num
  have hnot16 : ¬ Transcendental ℚ ((2 : ℝ) ^ (((2 : ℚ) : ℝ) ^ ((2 : ℚ) : ℝ))) := by
    rw [h16]
    intro htr
    exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (16 : ℚ)))
  have hset : pureTwoRpowLogRatioSixSet 2 = {(2 : ℝ)} := by
    rw [pureTwoRpowLogRatioSixSet_eq, hθ]
    simp
  have hadj_bot : IntermediateField.adjoin ℚ (pureTwoRpowLogRatioSixSet 2) = ⊥ := by
    rw [eq_bot_iff, hset, IntermediateField.adjoin_le_iff]
    rintro x rfl
    exact (⊥ : IntermediateField ℚ ℝ).natCast_mem 2
  have htr0 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (pureTwoRpowLogRatioSixSet 2)) = 0 := by
    rw [hadj_bot]
    have : Algebra.IsAlgebraic ℚ ↥(⊥ : IntermediateField ℚ ℝ) := by
      constructor
      intro z
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp z.2
      have hzq : z = algebraMap ℚ ↥(⊥ : IntermediateField ℚ ℝ) q := Subtype.ext hq.symm
      rw [hzq]
      exact isAlgebraic_algebraMap q
    exact trdeg_eq_zero
  refine ⟨hden, hθ, h2θ, h2θ2, hnot_pair, h16, hnot16, hset, htr0, ?_⟩
  rw [htr0]
  norm_num

/-- **Goal 4B (`o3_control_superRoot4_two_self_tower_duality`):**
At the true real fourth super-root `t_2 = superRoot4 2`, `1 < superRoot4 2` and
`PiTower.tetration (superRoot4 2) 4 = 2` hold unconditionally, and therefore the self-tower
duality `(2 : ℝ) ^ ((superRoot4 2) ^ (superRoot4 2)) = (PiTower.tetration (superRoot4 2) 3) ^
(PiTower.tetration (superRoot4 2) 3)` and all shift identities hold unconditionally at `t_2`. -/
theorem o3_control_superRoot4_two_self_tower_duality :
    1 < superRoot4 2 ∧
      PiTower.tetration (superRoot4 2) 4 = 2 ∧
      (PiTower.tetration (superRoot4 2) 4 = 2 →
        (2 : ℝ) ^ ((superRoot4 2) ^ (superRoot4 2)) =
          (PiTower.tetration (superRoot4 2) 3) ^ (PiTower.tetration (superRoot4 2) 3)) ∧
      (2 : ℝ) ^ ((superRoot4 2) ^ (superRoot4 2)) =
        (PiTower.tetration (superRoot4 2) 3) ^ (PiTower.tetration (superRoot4 2) 3) ∧
      (2 : ℝ) ^ PiTower.tetration (superRoot4 2) 3 =
        (superRoot4 2) ^ (PiTower.tetration (superRoot4 2) 3 ^ 2) ∧
      (∀ k : ℤ,
        (2 : ℝ) ^ (PiTower.tetration (superRoot4 2) 3 ^ k) =
          (superRoot4 2) ^ (PiTower.tetration (superRoot4 2) 3 ^ (k + 1))) := by
  obtain ⟨ht1, hteq⟩ := superRoot4_spec (y := 2) (by norm_num : (1 : ℝ) < 2)
  exact ⟨ht1, hteq,
    tet4_eq_two_implies_two_rpow_rpow_eq_tet3_rpow_tet3 ht1,
    tet4_eq_two_implies_two_rpow_rpow_eq_tet3_rpow_tet3 ht1 hteq,
    tet4_eq_two_implies_two_rpow_tet3_eq_rpow_sq ht1 hteq,
    tet4_eq_two_implies_two_rpow_tet3_zpow ht1 hteq⟩

end PiTower.Staging.W4B2T2Duality
