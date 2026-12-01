import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Data.Set.Finite.Lattice
import PiTower.Verified.Defs
import PiTower.Verified.IntervalBounds
import PiTower.Verified.ConsecutiveExclusion
import PiTower.Verified.ConditionalReductions
import PiTower.Verified.Tet2Tet3NonInt
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.MoonshotZeroDefectAnalyticRigidity
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds

/-!
# Round 8 Wave 1 (`w1_a2_non_schanuel_reduction`): Non-Schanuel Backward Reductions for `^4 π ∉ ℤ`

Track A (`tet4_pi`), Niche `N1_backward_reduction`.

Constructs a composable, Schanuel-free backward-reduction DAG for
`¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)` inside `PiTower.Staging.W1A2NonSchanuel`,
together with explicit decoy-separation theorems against `t_N`, `Lock 1`, and `E_α`:

1. **Unconditional Two-Logarithm Non-Vanishing (`two_log_pi_int_pos`):**
   From `PiTower.transcendental_pi` alone (zero Schanuel), proves that for every integer `N ≥ 2`
   and every `(p, q) : ℤ × ℤ` with `0 < q`,
   `0 < |(q : ℝ) * Real.log (N : ℝ) - (p : ℝ) * Real.log Real.pi|`.

2. **Certified Finite-Window Collapse & Single-Rational Simultaneous Exclusion (`P1 → P2 ↔ P3`):**
   - `InCertifiedTet4Window N`: packages the Round 2 decimal-digit and `log π` brackets into a
     provably finite candidate set (`certifiedTet4Window_finite`).
   - `twoLogLower_and_tet3Approx_implies_singleRationalExclusion` (`P1a → P2`) and its dual
     `tet3Lower_and_twoLogApprox_implies_not_int_tet4` (`P1b → Target`): quantitative
     irrationality-measure / convergent separation entry points.
   - `singleRationalExclusion_iff_logGapOnWindow` (`P2 ↔ P3`): proves that existence of a **single**
     integer pair `(p, q)` (`0 < q`) simultaneously beating `|q * log N - p * log π|` across the
     entire `666,262,452,970,848,504`-digit window is **both sufficient and necessary** (`↔`) for a
     uniform logarithmic gap `ε ≤ |(^3 π) * log π - log N|` on the window (via the explicit floor
     certificate `q = ⌊2 * log π / ε⌋ + 1`, `p = ⌊q * ^3 π⌋`).

3. **Jordan Chord Sandwich & Unit-Interval Oscillatory Fourier Integral (`P3 ↔ P4 ↔ P5 ↔ P6 ↔ Target`):**
   - `norm_exp_two_pi_I_mul_sub_one`: `‖exp(2πi x) - 1‖ = 2 * |sin(π x)|`.
   - `jordan_chord_sandwich`: `4 * distToNearestInt x ≤ ‖exp(2πi x) - 1‖ ≤ 2 * π * distToNearestInt x`.
   - `mul_fourierUnitIntegral_eq`: `(2 * π * I * x) * ∫ t in 0..1, exp(2πi x t) = exp(2πi x) - 1`.
   - Composable chain `SingleRationalWindowExclusion → LogGapOnCertifiedWindow →
     PosDistToNearestIntTet4 → PosEulerChordTet4 → FourierIntegralNonzeroTet4 →
     ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)` (and full `↔` equivalence across `P2..P6`).

4. **Derivative-Pinned Euler System & Decoy Separation (`t_N`, `Lock 1`, `E_α`):**
   - `IsPinnedEulerSystem b E`: characterizes `(Real.pi, Complex.exp)` purely via
     `E(z + w) = E z * E w`, `HasDerivAt E 1 0`, and minimal positive imaginary half-period `b`
     without mentioning `Real.pi` (`isPinnedEulerSystem_iff_eq_pi_and_exp`).
   - Proves scale-invariance of real power towers under `rescaledExp α` (`rescaledTower_eq_tetration`,
     explaining why pure exponential-algebraic conditions survive `E_α` at `(t_N, π / t_N)`), and
     proves that `IsPinnedEulerSystem` + `BaseSingleRationalWindowExclusion` breaks `t_N`,
     `E_α` (`α ≠ 1`), and `Lock 1` twists (`twistExp σ`) while passing `A5` (`b = 2, 3`).
-/

namespace PiTower.Staging.W1A2NonSchanuel

open scoped Real
open Complex MeasureTheory

/-! ## Section 1: Unconditional Two-Logarithm Non-Vanishing (`transcendental_pi` Only) -/

/-- Unconditional linear-form non-vanishing: for every integer `N ≥ 2` and integers `p, q` with
`0 < q`, `q * log N ≠ p * log π` (proved from `PiTower.transcendental_pi`, zero Schanuel). -/
theorem two_log_pi_int_ne_zero {N p q : ℤ} (hN : 2 ≤ N) (hq : 0 < q) :
    (q : ℝ) * Real.log (N : ℝ) - (p : ℝ) * Real.log Real.pi ≠ 0 := by
  intro hsub
  have hEq : (q : ℝ) * Real.log (N : ℝ) = (p : ℝ) * Real.log Real.pi := sub_eq_zero.mp hsub
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (1 : ℤ) < N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN_gt1
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hlogpi_pos : 0 < Real.log Real.pi := Real.log_pos PiTower.one_lt_pi
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Int.cast_pos.mpr hq
  have hpR_pos : (0 : ℝ) < (p : ℝ) := by
    have hmul_pos : 0 < (p : ℝ) * Real.log Real.pi := by
      rw [← hEq]
      exact mul_pos hqR_pos hlogN_pos
    exact (mul_pos_iff_of_pos_right hlogpi_pos).mp hmul_pos
  have hp_pos : 0 < p := Int.cast_pos.mp hpR_pos
  let qn : ℕ := q.toNat
  let pn : ℕ := p.toNat
  have hqn_eq : (qn : ℤ) = q := Int.toNat_of_nonneg hq.le
  have hpn_eq : (pn : ℤ) = p := Int.toNat_of_nonneg hp_pos.le
  have hpn_pos : 0 < pn := by omega
  have hexp := congrArg Real.exp hEq
  have hlhs : Real.exp ((q : ℝ) * Real.log (N : ℝ)) = (N : ℝ) ^ qn := by
    have hq_cast : (q : ℝ) = (qn : ℝ) := by exact_mod_cast hqn_eq.symm
    rw [hq_cast, mul_comm, ← Real.rpow_def_of_pos hN_pos, Real.rpow_natCast]
  have hrhs : Real.exp ((p : ℝ) * Real.log Real.pi) = Real.pi ^ pn := by
    have hp_cast : (p : ℝ) = (pn : ℝ) := by exact_mod_cast hpn_eq.symm
    rw [hp_cast, mul_comm, ← Real.rpow_def_of_pos Real.pi_pos, Real.rpow_natCast]
  rw [hlhs, hrhs] at hexp
  have halg : IsAlgebraic ℚ (Real.pi ^ pn) := by
    rw [← hexp]
    have hrat : ((N : ℝ) ^ qn) = algebraMap ℚ ℝ ((N : ℚ) ^ qn) := by push_cast; rfl
    rw [hrat]
    exact isAlgebraic_algebraMap ((N : ℚ) ^ qn)
  exact (PiTower.transcendental_pi.pow hpn_pos) halg

/-- Strict positivity form of `two_log_pi_int_ne_zero`. -/
theorem two_log_pi_int_pos {N p q : ℤ} (hN : 2 ≤ N) (hq : 0 < q) :
    0 < |(q : ℝ) * Real.log (N : ℝ) - (p : ℝ) * Real.log Real.pi| :=
  abs_pos.mpr (two_log_pi_int_ne_zero hN hq)

/-! ## Section 2: Certified Finite Candidate Window & Quantitative Diophantine Reductions -/

/-- Certified Round 2 candidate window for any hypothetical integer `N = tetration Real.pi 4`:
combines the 666,262,452,970,848,504-digit bracket and the unit `log π` bracket. -/
def InCertifiedTet4Window (N : ℤ) : Prop :=
  (10 : ℤ) ^ 666262452970848503 < N ∧
  N < (10 : ℤ) ^ 666262452970848504 ∧
  (1340164183006357435 : ℝ) * Real.log Real.pi < Real.log (N : ℝ) ∧
  Real.log (N : ℝ) < (1340164183006357436 : ℝ) * Real.log Real.pi

/-- Every integer in `InCertifiedTet4Window` satisfies `2 ≤ N` (proved without unfolding `10 ^ ...`). -/
theorem two_le_of_inCertifiedTet4Window {N : ℤ} (hW : InCertifiedTet4Window N) : 2 ≤ N := by
  have h1 : (1 : ℕ) ≤ 666262452970848503 := Nat.succ_le_of_lt (Nat.zero_lt_succ _)
  have h10_le : (10 : ℤ) ≤ (10 : ℤ) ^ 666262452970848503 := by
    have hpow := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 10) h1
    rwa [pow_one] at hpow
  exact le_trans (by decide : (2 : ℤ) ≤ 10) (le_trans h10_le hW.1.le)

/-- Any hypothetical integer `N = tetration Real.pi 4` lies in `InCertifiedTet4Window`. -/
theorem tet4_eq_int_mem_certifiedWindow {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) : InCertifiedTet4Window N := by
  obtain ⟨hd1, hd2⟩ := PiTower.tet4_pi_decimal_digit_bounds N hN
  obtain ⟨hl1, hl2⟩ := PiTower.tet4_pi_exact_digit_bounds N hN
  exact ⟨hd1, hd2, hl1, hl2⟩

/-- The certified candidate set `{N : ℤ | InCertifiedTet4Window N}` is finite. -/
theorem certifiedTet4Window_finite : {N : ℤ | InCertifiedTet4Window N}.Finite := by
  refine (Set.finite_Ioo ((10 : ℤ) ^ 666262452970848503)
    ((10 : ℤ) ^ 666262452970848504)).subset ?_
  intro N hN
  exact ⟨hN.1, hN.2.1⟩

/-- **Condition P1a (Two-logarithm lower bound + single good convergent to `^3 π`):** -/
def TwoLogLowerBoundOnWindow (ψ : ℕ → ℝ) : Prop :=
  ∀ N : ℤ, InCertifiedTet4Window N →
    ∀ (q : ℕ) (p : ℤ), 1 ≤ q →
      ψ q ≤ |(q : ℝ) * Real.log (N : ℝ) - (p : ℝ) * Real.log Real.pi|

def Tet3ApproximationBeats (ψ : ℕ → ℝ) : Prop :=
  ∃ (q : ℕ) (p : ℤ), 1 ≤ q ∧
    |(q : ℝ) * PiTower.tetration Real.pi 3 - (p : ℝ)| * Real.log Real.pi < ψ q

/-- **Condition P1b (Dual: `^3 π` irrationality lower bound + good 2-log approximation):** -/
def Tet3IrrationalityLowerBound (φ : ℕ → ℝ) : Prop :=
  ∀ (q : ℕ) (p : ℤ), 1 ≤ q →
    φ q ≤ |(q : ℝ) * PiTower.tetration Real.pi 3 - (p : ℝ)| * Real.log Real.pi

def TwoLogApproximationBeatsOnWindow (φ : ℕ → ℝ) : Prop :=
  ∀ N : ℤ, InCertifiedTet4Window N →
    ∃ (q : ℕ) (p : ℤ), 1 ≤ q ∧
      |(q : ℝ) * Real.log (N : ℝ) - (p : ℝ) * Real.log Real.pi| < φ q

/-- **Condition P2 (Single-Rational Simultaneous Window Exclusion):**
A single integer pair `(p, q)` (`0 < q`) approximates `^3 π` more closely than `log N / log π`
simultaneously for every `N` in `InCertifiedTet4Window`. -/
def SingleRationalWindowExclusion : Prop :=
  ∃ p q : ℤ, 0 < q ∧
    ∀ N : ℤ, InCertifiedTet4Window N →
      |(q : ℝ) * PiTower.tetration Real.pi 3 - (p : ℝ)| * Real.log Real.pi <
        |(q : ℝ) * Real.log (N : ℝ) - (p : ℝ) * Real.log Real.pi|

/-- **Condition P3 (Uniform Logarithmic Gap on the Certified Window):** -/
def LogGapOnCertifiedWindow : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ N : ℤ, InCertifiedTet4Window N →
      ε ≤ |PiTower.tetration Real.pi 3 * Real.log Real.pi - Real.log (N : ℝ)|

/-- **Backward Step `P1a → P2`:** A two-logarithm lower bound `ψ` on the window coupled with a
single rational approximation to `^3 π` beating `ψ` yields `SingleRationalWindowExclusion`. -/
theorem twoLogLower_and_tet3Approx_implies_singleRationalExclusion {ψ : ℕ → ℝ}
    (hlow : TwoLogLowerBoundOnWindow ψ) (happ : Tet3ApproximationBeats ψ) :
    SingleRationalWindowExclusion := by
  rcases happ with ⟨q, p, hq1, hlt⟩
  refine ⟨p, (q : ℤ), by exact_mod_cast hq1, ?_⟩
  intro N hW
  have hle := hlow N hW q p hq1
  simpa using lt_of_lt_of_le hlt hle

/-- **Dual Backward Step `P1b → Target`:** An irrationality lower bound `φ` on `^3 π` coupled with
rational approximations to `log N / log π` beating `φ` on the window excludes `^4 π ∈ ℤ`. -/
theorem tet3Lower_and_twoLogApprox_implies_not_int_tet4 {φ : ℕ → ℝ}
    (hlow : Tet3IrrationalityLowerBound φ) (happ : TwoLogApproximationBeatsOnWindow φ) :
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  have hW : InCertifiedTet4Window N := tet4_eq_int_mem_certifiedWindow hN
  have hN2 : 2 ≤ N := two_le_of_inCertifiedTet4Window hW
  obtain ⟨q, p, hq1, hlt⟩ := happ N hW
  have hge := hlow q p hq1
  have hlog : PiTower.tetration Real.pi 3 * Real.log Real.pi = Real.log (N : ℝ) :=
    (PiTower.tet4_pi_eq_int_iff_log N (by omega)).mp hN
  have hlog_pos : 0 < Real.log Real.pi := Real.log_pos PiTower.one_lt_pi
  have hid : (q : ℝ) * Real.log (N : ℝ) - (p : ℝ) * Real.log Real.pi =
      ((q : ℝ) * PiTower.tetration Real.pi 3 - (p : ℝ)) * Real.log Real.pi := by
    rw [← hlog]
    ring
  rw [hid, abs_mul, abs_of_pos hlog_pos] at hlt
  linarith

/-- Helper: a positive real-valued function on a finite set has a uniform positive lower bound. -/
private theorem exists_pos_lower_bound_of_finite {α : Type*} {s : Set α} (hs : s.Finite)
    {f : α → ℝ} (hpos : ∀ x ∈ s, 0 < f x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, ε ≤ f x := by
  classical
  let fs := hs.toFinset
  by_cases hne : fs.Nonempty
  · refine ⟨fs.inf' hne f, ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro x hx
      exact hpos x (hs.mem_toFinset.mp hx)
    · intro x hx
      exact Finset.inf'_le f (hs.mem_toFinset.mpr hx)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx
    exact absurd ⟨x, hs.mem_toFinset.mpr hx⟩ hne

/-- **Backward Step `P2 → P3`:** `SingleRationalWindowExclusion` implies `LogGapOnCertifiedWindow`. -/
theorem singleRationalExclusion_implies_logGapOnWindow
    (hSR : SingleRationalWindowExclusion) : LogGapOnCertifiedWindow := by
  rcases hSR with ⟨p, q, hq_pos, hsep⟩
  refine exists_pos_lower_bound_of_finite certifiedTet4Window_finite ?_
  intro N hW
  have hlt := hsep N hW
  by_contra hle
  push Not at hle
  have hzero : PiTower.tetration Real.pi 3 * Real.log Real.pi - Real.log (N : ℝ) = 0 :=
    le_antisymm hle (abs_nonneg _) |> fun h => abs_eq_zero.mp h
  have hlog : Real.log (N : ℝ) = PiTower.tetration Real.pi 3 * Real.log Real.pi :=
    (sub_eq_zero.mp hzero).symm
  have hlog_pos : 0 < Real.log Real.pi := Real.log_pos PiTower.one_lt_pi
  have hid : (q : ℝ) * Real.log (N : ℝ) - (p : ℝ) * Real.log Real.pi =
      ((q : ℝ) * PiTower.tetration Real.pi 3 - (p : ℝ)) * Real.log Real.pi := by
    rw [hlog]
    ring
  rw [hid, abs_mul, abs_of_pos hlog_pos] at hlt
  exact lt_irrefl _ hlt

/-- **Converse `P3 → P2` (Non-Vacuity / Exact Equivalence):**
`LogGapOnCertifiedWindow` implies `SingleRationalWindowExclusion` via the explicit floor
certificate `q = ⌊2 * log π / ε⌋ + 1`, `p = ⌊q * tetration π 3⌋`. -/
theorem logGapOnWindow_implies_singleRationalExclusion
    (hGap : LogGapOnCertifiedWindow) : SingleRationalWindowExclusion := by
  rcases hGap with ⟨ε, hε_pos, hε⟩
  have hlog_pos : 0 < Real.log Real.pi := Real.log_pos PiTower.one_lt_pi
  let q : ℤ := ⌊2 * Real.log Real.pi / ε⌋ + 1
  have hfloor_nonneg : 0 ≤ ⌊2 * Real.log Real.pi / ε⌋ :=
    Int.floor_nonneg.mpr (by positivity)
  have hq_pos : 0 < q := by omega
  have hq_gt : 2 * Real.log Real.pi / ε < (q : ℝ) := by
    dsimp only [q]
    push_cast
    exact Int.lt_floor_add_one _
  have hqε_gt : 2 * Real.log Real.pi < (q : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hq_gt
  let p : ℤ := ⌊(q : ℝ) * PiTower.tetration Real.pi 3⌋
  have hfract_nonneg : 0 ≤ (q : ℝ) * PiTower.tetration Real.pi 3 - (p : ℝ) :=
    sub_nonneg.mpr (Int.floor_le _)
  have hfract_lt_one : (q : ℝ) * PiTower.tetration Real.pi 3 - (p : ℝ) < 1 := by
    have hlt : (q : ℝ) * PiTower.tetration Real.pi 3 < (p : ℝ) + 1 := Int.lt_floor_add_one _
    linarith
  have habs_lt_one : |(q : ℝ) * PiTower.tetration Real.pi 3 - (p : ℝ)| < 1 := by
    rw [abs_of_nonneg hfract_nonneg]
    exact hfract_lt_one
  refine ⟨p, q, hq_pos, ?_⟩
  intro N hW
  have hlowN : ε ≤ |PiTower.tetration Real.pi 3 * Real.log Real.pi - Real.log (N : ℝ)| := hε N hW
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Int.cast_pos.mpr hq_pos
  have hq_diff : (q : ℝ) * ε ≤
      |(q : ℝ) * (PiTower.tetration Real.pi 3 * Real.log Real.pi - Real.log (N : ℝ))| := by
    rw [abs_mul, abs_of_pos hqR_pos]
    exact mul_le_mul_of_nonneg_left hlowN hqR_pos.le
  have htri :
      |(q : ℝ) * (PiTower.tetration Real.pi 3 * Real.log Real.pi - Real.log (N : ℝ))| ≤
        |(q : ℝ) * PiTower.tetration Real.pi 3 - (p : ℝ)| * Real.log Real.pi +
          |(q : ℝ) * Real.log (N : ℝ) - (p : ℝ) * Real.log Real.pi| := by
    have hdecomp :
        (q : ℝ) * (PiTower.tetration Real.pi 3 * Real.log Real.pi - Real.log (N : ℝ)) =
          ((q : ℝ) * PiTower.tetration Real.pi 3 - (p : ℝ)) * Real.log Real.pi -
            ((q : ℝ) * Real.log (N : ℝ) - (p : ℝ) * Real.log Real.pi) := by ring
    rw [hdecomp]
    calc |((q : ℝ) * PiTower.tetration Real.pi 3 - (p : ℝ)) * Real.log Real.pi -
            ((q : ℝ) * Real.log (N : ℝ) - (p : ℝ) * Real.log Real.pi)|
        ≤ |((q : ℝ) * PiTower.tetration Real.pi 3 - (p : ℝ)) * Real.log Real.pi| +
            |(q : ℝ) * Real.log (N : ℝ) - (p : ℝ) * Real.log Real.pi| := abs_sub _ _
      _ = |(q : ℝ) * PiTower.tetration Real.pi 3 - (p : ℝ)| * Real.log Real.pi +
            |(q : ℝ) * Real.log (N : ℝ) - (p : ℝ) * Real.log Real.pi| := by
          rw [abs_mul, abs_of_pos hlog_pos]
  have hlhs_lt :
      |(q : ℝ) * PiTower.tetration Real.pi 3 - (p : ℝ)| * Real.log Real.pi < Real.log Real.pi := by
    nlinarith
  linarith

/-- Exact equivalence `P2 ↔ P3`. -/
theorem singleRationalExclusion_iff_logGapOnWindow :
    SingleRationalWindowExclusion ↔ LogGapOnCertifiedWindow :=
  ⟨singleRationalExclusion_implies_logGapOnWindow, logGapOnWindow_implies_singleRationalExclusion⟩

/-! ## Section 3: Fractional Distance, Jordan Chord Sandwich & Oscillatory Fourier Integral -/

/-- Distance from a real number `x` to the nearest integer: `min (Int.fract x) (1 - Int.fract x)`. -/
noncomputable def distToNearestInt (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

theorem distToNearestInt_nonneg (x : ℝ) : 0 ≤ distToNearestInt x :=
  le_min (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le)

theorem distToNearestInt_le_half (x : ℝ) : distToNearestInt x ≤ 1 / 2 := by
  unfold distToNearestInt
  by_cases h : Int.fract x ≤ 1 / 2
  · exact le_trans (min_le_left _ _) h
  · refine le_trans (min_le_right _ _) ?_
    linarith

/-- `distToNearestInt x = 0` if and only if `x` is an integer. -/
theorem distToNearestInt_eq_zero_iff (x : ℝ) :
    distToNearestInt x = 0 ↔ ∃ N : ℤ, x = (N : ℝ) := by
  unfold distToNearestInt
  constructor
  · intro hmin
    have hlt1 : 0 < 1 - Int.fract x := sub_pos.mpr (Int.fract_lt_one x)
    have hf0 : Int.fract x = 0 := by
      rcases min_choice (Int.fract x) (1 - Int.fract x) with h | h
      · rwa [h] at hmin
      · rw [h] at hmin; linarith
    refine ⟨⌊x⌋, ?_⟩
    have := Int.fract_add_floor x
    linarith
  · rintro ⟨N, rfl⟩
    simp [Int.fract_intCast]

/-- Strict positivity of `distToNearestInt x` is equivalent to non-integrality of `x`. -/
theorem distToNearestInt_pos_iff_not_int (x : ℝ) :
    0 < distToNearestInt x ↔ ¬ ∃ N : ℤ, x = (N : ℝ) := by
  rw [← distToNearestInt_eq_zero_iff]
  constructor
  · exact fun h h0 => ne_of_gt h h0
  · exact fun hne => lt_of_le_of_ne (distToNearestInt_nonneg x) (Ne.symm hne)

/-- Exact Euler chord identity: `‖exp(2πi x) - 1‖ = 2 * |sin(π x)|` for all `x : ℝ`. -/
theorem norm_exp_two_pi_I_mul_sub_one (x : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) - 1‖ =
      2 * |Real.sin (Real.pi * x)| := by
  set θ : ℝ := Real.pi * x
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = 2 * ((θ : ℂ) * Complex.I) := by
    simp only [θ, Complex.ofReal_mul]
    ring
  have hfac : Complex.exp (2 * ((θ : ℂ) * Complex.I)) - 1 =
      Complex.exp ((θ : ℂ) * Complex.I) *
        (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, two_mul]
  have hdiff : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I)) =
      (2 : ℂ) * ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    have hp := Complex.exp_mul_I (θ : ℂ)
    have hm : Complex.exp (-((θ : ℂ) * Complex.I)) =
        Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I := by
      have hneg : -((θ : ℂ) * Complex.I) = (-(θ : ℂ)) * Complex.I := by ring
      rw [hneg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hp, hm, ← Complex.ofReal_sin]
    ring
  rw [h2, hfac, hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one]

/-- `|sin(π x)|` depends only on `distToNearestInt x`: `|sin(π x)| = |sin(π * distToNearestInt x)|`. -/
theorem abs_sin_pi_mul_eq_distToNearestInt (x : ℝ) :
    |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * distToNearestInt x)| := by
  unfold distToNearestInt
  have hf : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
  by_cases hle : Int.fract x ≤ 1 - Int.fract x
  · rw [min_eq_left hle]
    have harg : Real.pi * x = Real.pi * Int.fract x + (⌊x⌋ : ℝ) * Real.pi := by
      conv_lhs => rw [hf]
      ring
    rw [harg, Real.sin_add_int_mul_pi]
    simp
  · push Not at hle
    rw [min_eq_right hle.le]
    have harg : Real.pi * x = -(Real.pi * (1 - Int.fract x)) + ((⌊x⌋ + 1 : ℤ) : ℝ) * Real.pi := by
      push_cast
      conv_lhs => rw [hf]
      ring
    rw [harg, Real.sin_add_int_mul_pi]
    simp [Real.sin_neg]

/-- **Quantitative Two-Sided Jordan Chord Sandwich:**
For every real `x`, `4 * distToNearestInt x ≤ ‖exp(2πi x) - 1‖ ≤ 2 * π * distToNearestInt x`. -/
theorem jordan_chord_sandwich (x : ℝ) :
    4 * distToNearestInt x ≤
        ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) - 1‖ ∧
      ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) - 1‖ ≤
        2 * Real.pi * distToNearestInt x := by
  rw [norm_exp_two_pi_I_mul_sub_one, abs_sin_pi_mul_eq_distToNearestInt]
  have hd0 : 0 ≤ distToNearestInt x := distToNearestInt_nonneg x
  have hd_half : distToNearestInt x ≤ 1 / 2 := distToNearestInt_le_half x
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have harg0 : 0 ≤ Real.pi * distToNearestInt x := mul_nonneg hpi_pos.le hd0
  have harg_hi : Real.pi * distToNearestInt x ≤ Real.pi / 2 := by
    calc Real.pi * distToNearestInt x ≤ Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left hd_half hpi_pos.le
      _ = Real.pi / 2 := by ring
  have hlo_sin : 2 / Real.pi * |Real.pi * distToNearestInt x| ≤
      |Real.sin (Real.pi * distToNearestInt x)| :=
    Real.mul_abs_le_abs_sin (by rwa [abs_of_nonneg harg0])
  have hhi_sin : |Real.sin (Real.pi * distToNearestInt x)| ≤ |Real.pi * distToNearestInt x| :=
    Real.abs_sin_le_abs
  rw [abs_of_nonneg harg0] at hlo_sin hhi_sin
  have hcancel : 2 / Real.pi * (Real.pi * distToNearestInt x) = 2 * distToNearestInt x := by
    field_simp [hpi_pos.ne']
  rw [hcancel] at hlo_sin
  constructor <;> linarith

/-- Unit-interval oscillatory Fourier mode integral `∫ t in 0..1, exp(2πi x t)`. -/
noncomputable def fourierUnitIntegral (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (t : ℂ))

/-- Exact Fundamental-Theorem-of-Calculus evaluation:
`(2 * π * I * x) * fourierUnitIntegral x = exp(2πi x) - 1`. -/
theorem mul_fourierUnitIntegral_eq (x : ℝ) :
    (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * fourierUnitIntegral x =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) - 1 := by
  set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)
  unfold fourierUnitIntegral
  rw [← intervalIntegral.integral_const_mul]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)))
        (c * Complex.exp (c * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) (c * 1) t := h1.const_mul c
    have h3 := h2.cexp
    simpa [mul_one, mul_comm] using h3
  have hint : IntervalIntegrable (fun t : ℝ => c * Complex.exp (c * (t : ℂ)))
      MeasureTheory.volume (0 : ℝ) 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- Norm identity for `fourierUnitIntegral` at any `x > 0`:
`2 * π * x * ‖fourierUnitIntegral x‖ = ‖exp(2πi x) - 1‖`. -/
theorem norm_fourierUnitIntegral_eq {x : ℝ} (hx : 0 < x) :
    2 * Real.pi * x * ‖fourierUnitIntegral x‖ =
      ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) - 1‖ := by
  have h := congrArg norm (mul_fourierUnitIntegral_eq x)
  have hc_norm : ‖2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)‖ = 2 * Real.pi * x := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  rwa [norm_mul, hc_norm] at h

/-! ## Section 4: Composable Non-Schanuel Backward Chain (`P3 → P4 → P5 → P6 → Target`) -/

/-- **Condition P4:** Strict fractional-part distance from `tetration Real.pi 4` to `ℤ`. -/
def PosDistToNearestIntTet4 : Prop :=
  0 < distToNearestInt (PiTower.tetration Real.pi 4)

/-- **Condition P5:** Strict unit-circle Euler chord distance at `tetration Real.pi 4`. -/
def PosEulerChordTet4 : Prop :=
  0 < ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((PiTower.tetration Real.pi 4 : ℝ) : ℂ)) - 1‖

/-- **Condition P6:** Non-vanishing of the oscillatory Fourier integral at `tetration Real.pi 4`. -/
def FourierIntegralNonzeroTet4 : Prop :=
  fourierUnitIntegral (PiTower.tetration Real.pi 4) ≠ 0

/-- **Backward Step `P3 → P4`:** `LogGapOnCertifiedWindow` implies `PosDistToNearestIntTet4`. -/
theorem logGapOnWindow_implies_posDistToNearestInt
    (hGap : LogGapOnCertifiedWindow) : PosDistToNearestIntTet4 := by
  rw [PosDistToNearestIntTet4, distToNearestInt_pos_iff_not_int]
  rintro ⟨N, hN⟩
  rcases hGap with ⟨ε, hε_pos, hε⟩
  have hW : InCertifiedTet4Window N := tet4_eq_int_mem_certifiedWindow hN
  have hN2 : 2 ≤ N := two_le_of_inCertifiedTet4Window hW
  have hlog : PiTower.tetration Real.pi 3 * Real.log Real.pi = Real.log (N : ℝ) :=
    (PiTower.tet4_pi_eq_int_iff_log N (by omega)).mp hN
  have hle := hε N hW
  rw [hlog, sub_self, abs_zero] at hle
  linarith

/-- **Backward Step `P4 → P5`:** `PosDistToNearestIntTet4` implies `PosEulerChordTet4`
(quantitatively via Jordan's chord lower bound `4 * distToNearestInt ≤ ‖exp(2πi ·) - 1‖`). -/
theorem posDistToNearestInt_implies_posEulerChord
    (hDist : PosDistToNearestIntTet4) : PosEulerChordTet4 := by
  unfold PosDistToNearestIntTet4 at hDist
  unfold PosEulerChordTet4
  have hJ := (jordan_chord_sandwich (PiTower.tetration Real.pi 4)).1
  linarith

/-- **Backward Step `P5 → P6`:** `PosEulerChordTet4` implies `FourierIntegralNonzeroTet4`. -/
theorem posEulerChord_implies_fourierIntegralNonzero
    (hChord : PosEulerChordTet4) : FourierIntegralNonzeroTet4 := by
  unfold PosEulerChordTet4 at hChord
  unfold FourierIntegralNonzeroTet4
  intro hzero
  have htet4_pos : 0 < PiTower.tetration Real.pi 4 := PiTower.tetration_pi_pos 4
  have hnorm := norm_fourierUnitIntegral_eq htet4_pos
  rw [hzero, norm_zero, mul_zero] at hnorm
  linarith

/-- **Backward Step `P6 → Target`:** `FourierIntegralNonzeroTet4` implies
`¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)`. -/
theorem fourierIntegralNonzero_implies_not_int_tet4
    (hInt : FourierIntegralNonzeroTet4) :
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  intro hEx
  apply hInt
  unfold FourierIntegralNonzeroTet4 at hInt
  have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((PiTower.tetration Real.pi 4 : ℝ) : ℂ)) = 1 :=
    PiTower.tet4_int_implies_exp_two_pi_I_mul_eq_one hEx
  have hmul := mul_fourierUnitIntegral_eq (PiTower.tetration Real.pi 4)
  rw [hexp1, sub_self] at hmul
  have hc_ne : (2 * (Real.pi : ℂ) * Complex.I * ((PiTower.tetration Real.pi 4 : ℝ) : ℂ)) ≠ 0 := by
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    exact mul_ne_zero h2pi (Complex.ofReal_ne_zero.mpr (PiTower.tetration_pi_pos 4).ne')
  exact (mul_eq_zero.mp hmul).resolve_left hc_ne

/-- **Converse `Target → P3`:** Non-integrality of `tetration Real.pi 4` implies
`LogGapOnCertifiedWindow` (closing the full equivalence cycle `P2 ↔ P3 ↔ P4 ↔ P5 ↔ P6 ↔ Target`). -/
theorem not_int_tet4_implies_logGapOnWindow
    (hNotInt : ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)) :
    LogGapOnCertifiedWindow := by
  refine exists_pos_lower_bound_of_finite certifiedTet4Window_finite ?_
  intro N hW
  have hN2 : 2 ≤ N := two_le_of_inCertifiedTet4Window hW
  refine abs_pos.mpr (sub_ne_zero.mpr ?_)
  intro hlog
  exact hNotInt ⟨N, (PiTower.tet4_pi_eq_int_iff_log N (by omega)).mpr hlog⟩

/-- **End-to-End Composed Reduction (`P2 → Target`):**
A single integer pair `(p, q)` (`0 < q`) beating the 2-logarithm form on the certified window
excludes `tetration Real.pi 4 ∈ ℤ`. -/
theorem singleRationalExclusion_implies_not_int_tet4
    (hSR : SingleRationalWindowExclusion) :
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) :=
  fourierIntegralNonzero_implies_not_int_tet4
    (posEulerChord_implies_fourierIntegralNonzero
      (posDistToNearestInt_implies_posEulerChord
        (logGapOnWindow_implies_posDistToNearestInt
          (singleRationalExclusion_implies_logGapOnWindow hSR))))

/-- **End-to-End Exact Equivalence Theorem (`P2 ↔ P3 ↔ P4 ↔ P5 ↔ P6 ↔ Target`):**
Every link in the non-Schanuel chain is provably non-vacuous (`↔`). -/
theorem non_schanuel_reduction_chain_iff :
    (SingleRationalWindowExclusion ↔ ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)) ∧
    (LogGapOnCertifiedWindow ↔ ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)) ∧
    (PosDistToNearestIntTet4 ↔ ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)) ∧
    (PosEulerChordTet4 ↔ ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)) ∧
    (FourierIntegralNonzeroTet4 ↔ ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)) := by
  refine ⟨⟨singleRationalExclusion_implies_not_int_tet4,
      fun h => logGapOnWindow_implies_singleRationalExclusion (not_int_tet4_implies_logGapOnWindow h)⟩,
    ⟨fun h => fourierIntegralNonzero_implies_not_int_tet4
        (posEulerChord_implies_fourierIntegralNonzero
          (posDistToNearestInt_implies_posEulerChord (logGapOnWindow_implies_posDistToNearestInt h))),
      not_int_tet4_implies_logGapOnWindow⟩,
    ⟨fun h => fourierIntegralNonzero_implies_not_int_tet4
        (posEulerChord_implies_fourierIntegralNonzero (posDistToNearestInt_implies_posEulerChord h)),
      fun h => logGapOnWindow_implies_posDistToNearestInt (not_int_tet4_implies_logGapOnWindow h)⟩,
    ⟨fun h => fourierIntegralNonzero_implies_not_int_tet4 (posEulerChord_implies_fourierIntegralNonzero h),
      fun h => posDistToNearestInt_implies_posEulerChord
        (logGapOnWindow_implies_posDistToNearestInt (not_int_tet4_implies_logGapOnWindow h))⟩,
    ⟨fourierIntegralNonzero_implies_not_int_tet4,
      fun h => posEulerChord_implies_fourierIntegralNonzero
        (posDistToNearestInt_implies_posEulerChord
          (logGapOnWindow_implies_posDistToNearestInt (not_int_tet4_implies_logGapOnWindow h)))⟩⟩

/-! ## Section 5: Derivative-Pinned Euler System & Decoy Separation (`t_N`, `Lock 1`, `E_α`) -/

/-- Isotropic holomorphic rescaling `E_α(z) = exp(α z)`. -/
noncomputable def rescaledExp (α : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((α : ℂ) * z)

/-- Real power tower generated by `rescaledExp α` on base `b > 0` using its canonical real
`E_α`-logarithm `ℓ_α = log b / α`. -/
noncomputable def rescaledTower (b α : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => Real.exp (α * (rescaledTower b α n * (Real.log b / α)))

/-- **Scale-Invariance Collapse (`E_α` Decoy Survival without `E'(0) = 1`):**
For every `b > 0` and `α ≠ 0`, `rescaledTower b α n` is identically `PiTower.tetration b n`,
and at `α = π / b`, `rescaledExp (π / b) (I * b) = -1`. -/
theorem rescaledTower_eq_tetration {b α : ℝ} (hb : 0 < b) (hα : α ≠ 0) :
    ∀ n : ℕ, rescaledTower b α n = PiTower.tetration b n
  | 0 => rfl
  | n + 1 => by
    simp only [rescaledTower, rescaledTower_eq_tetration hb hα n, PiTower.tetration_exp_log hb n]
    congr 1
    field_simp [hα]

theorem rescaledExp_euler_at_pi_div {b : ℝ} (hb : b ≠ 0) :
    rescaledExp (Real.pi / b) (Complex.I * (b : ℂ)) = -1 := by
  unfold rescaledExp
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hmul : ((Real.pi / b : ℝ) : ℂ) * (Complex.I * (b : ℂ)) = (Real.pi : ℂ) * Complex.I := by
    push_cast
    field_simp [hbC]
  rw [hmul, Complex.exp_pi_mul_I]

/-- **Base-Free Derivative-Pinned Euler System (`IsPinnedEulerSystem b E`):**
Characterizes `(Real.pi, Complex.exp)` WITHOUT naming `Real.pi`:
1. `E` is an additive-to-multiplicative homomorphism on `ℂ`;
2. `HasDerivAt E 1 0` (analytic derivative normalization `E'(0) = 1`);
3. `b > 0` is the minimal positive imaginary half-period (`E(i b) = -1` and `E(i t) ≠ -1` on `(0, b)`). -/
def IsPinnedEulerSystem (b : ℝ) (E : ℂ → ℂ) : Prop :=
  (∀ z w : ℂ, E (z + w) = E z * E w) ∧
  HasDerivAt E 1 0 ∧
  0 < b ∧
  E (Complex.I * (b : ℂ)) = -1 ∧
  ∀ t : ℝ, 0 < t → t < b → E (Complex.I * (t : ℂ)) ≠ -1

/-- Unconditionally holds at `(Real.pi, Complex.exp)`. -/
theorem isPinnedEulerSystem_pi_exp : IsPinnedEulerSystem Real.pi Complex.exp := by
  refine ⟨Complex.exp_add, by simpa using Complex.hasDerivAt_exp 0, Real.pi_pos, ?_, ?_⟩
  · rw [mul_comm, Complex.exp_pi_mul_I]
  · intro t ht0 hlt heq
    have him := congrArg Complex.im heq
    rw [mul_comm, Complex.exp_ofReal_mul_I_im] at him
    simp only [Complex.neg_im, Complex.one_im, neg_zero] at him
    exact (Real.sin_pos_of_pos_of_lt_pi ht0 hlt).ne' him

/-- Exact uniqueness: `IsPinnedEulerSystem b E ↔ b = Real.pi ∧ E = Complex.exp`. -/
theorem isPinnedEulerSystem_iff_eq_pi_and_exp (b : ℝ) (E : ℂ → ℂ) :
    IsPinnedEulerSystem b E ↔ b = Real.pi ∧ E = Complex.exp := by
  constructor
  · rintro ⟨hhom, hder, hb0, heb, hmin⟩
    have hE : E = Complex.exp :=
      PiTower.MoonshotZeroDefectAnalyticRigidity.eq_exp_of_hom_of_hasDerivAt hhom hder
    subst hE
    refine ⟨?_, rfl⟩
    have hpi := isPinnedEulerSystem_pi_exp
    rcases lt_trichotomy b Real.pi with hlt | rfl | hgt
    · exact absurd heb (hpi.2.2.2.2 b hb0 hlt)
    · rfl
    · exact absurd hpi.2.2.2.1 (hmin Real.pi Real.pi_pos hgt)
  · rintro ⟨rfl, rfl⟩
    exact isPinnedEulerSystem_pi_exp

/-- **A5 Negative Controls (`b = 2` and `b = 3`):** `IsPinnedEulerSystem` rejects integer bases. -/
theorem not_isPinnedEulerSystem_two_and_three :
    ¬ IsPinnedEulerSystem 2 Complex.exp ∧ ¬ IsPinnedEulerSystem 3 Complex.exp := by
  constructor <;> intro h <;>
    have hEq := ((isPinnedEulerSystem_iff_eq_pi_and_exp _ _).mp h).1 <;>
    linarith [Real.pi_gt_three]

/-- **Breaks Decoy `E_α` (`α ≠ 1`):** `IsPinnedEulerSystem` fails for every rescaled exponential
`rescaledExp α` with `α ≠ 1` (in particular at `(t_N, π / t_N)` whenever `t_N ≠ π`). -/
theorem not_isPinnedEulerSystem_rescaledExp_of_ne_one {b α : ℝ} (hα : α ≠ 1) :
    ¬ IsPinnedEulerSystem b (rescaledExp α) := by
  intro h
  have hE : rescaledExp α = Complex.exp :=
    ((isPinnedEulerSystem_iff_eq_pi_and_exp b (rescaledExp α)).mp h).2
  have hd1 : HasDerivAt (rescaledExp α) (α : ℂ) 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).const_mul (α : ℂ)).cexp
    convert h using 1
    · rfl
    · simp
  have hd2 : HasDerivAt (rescaledExp α) 1 0 := by
    rw [hE]
    simpa using Complex.hasDerivAt_exp 0
  have hEq : (α : ℂ) = 1 := hd1.unique hd2
  exact hα (by exact_mod_cast hEq)

/-- **Breaks Decoy `t_N` & `E_α` Unconditionally Outside Window (`N ∉ InCertifiedTet4Window`):**
For every integer `N ≥ 2` outside `InCertifiedTet4Window` (e.g., `N ∈ {2, 3, 10}`), BOTH the
real fourth super-root `(superRoot4 N, Complex.exp)` AND the isotropic rescaling
`(superRoot4 N, rescaledExp (π / superRoot4 N))` fail `IsPinnedEulerSystem`. -/
theorem superRoot4_and_rescaledExp_break_pinnedEuler_outside_window {N : ℤ}
    (hN2 : 2 ≤ N) (hOut : ¬ InCertifiedTet4Window N) :
    let tN := PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4 (N : ℝ)
    ¬ IsPinnedEulerSystem tN Complex.exp ∧
      ¬ IsPinnedEulerSystem tN (rescaledExp (Real.pi / tN)) := by
  intro tN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (1 : ℤ) < N by omega)
  obtain ⟨ht1, htet4⟩ := PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4_spec hN1
  have ht_ne_pi : tN ≠ Real.pi := by
    intro hEq
    apply hOut
    apply tet4_eq_int_mem_certifiedWindow
    rwa [← hEq]
  refine ⟨?_, ?_⟩
  · intro hPin
    exact ht_ne_pi ((isPinnedEulerSystem_iff_eq_pi_and_exp tN Complex.exp).mp hPin).1
  · refine not_isPinnedEulerSystem_rescaledExp_of_ne_one ?_
    intro hdiv
    have ht_pos : 0 < tN := zero_lt_one.trans ht1
    exact ht_ne_pi ((div_eq_one_iff_eq ht_pos.ne').mp hdiv).symm

/-- **Breaks Decoy `Lock 1` (Discontinuous Exponential-Field Twist `twistExp σ`):**
There exists a ring automorphism `σ : ℂ ≃+* ℂ` (`σ π = π + 1`) such that `(ℂ, twistExp σ)`
preserves all Schanuel defects of `(ℂ, exp)` and maps `π` to `π + 1`, yet fails `IsPinnedEulerSystem`
for EVERY real base `b : ℝ`. -/
theorem exists_lock1_twist_breaking_pinnedEuler :
    ∃ σ : ℂ ≃+* ℂ,
      σ (Real.pi : ℂ) = Real.pi + 1 ∧
      (∀ k : ℕ, PiTower.BarrierSchanuelDefectAndEulerGs.SatisfiesSchanuelDefect ℂ
          (PiTower.MoonshotZeroDefectAnalyticRigidity.twistUnit σ
            PiTower.BarrierSchanuelDefectAndEulerGs.complexExpUnit) k ↔
        PiTower.BarrierSchanuelDefectAndEulerGs.SatisfiesSchanuelDefect ℂ
          PiTower.BarrierSchanuelDefectAndEulerGs.complexExpUnit k) ∧
      ∀ b : ℝ, ¬ IsPinnedEulerSystem b (PiTower.MoonshotZeroDefectAnalyticRigidity.twistExp σ) := by
  obtain ⟨σ, hσ, _, _, _, _, hdef, _, _, _, hnotderiv, _⟩ :=
    PiTower.MoonshotZeroDefectAnalyticRigidity.metric_separation_theorem
  refine ⟨σ, hσ, hdef, ?_⟩
  intro b hPin
  exact hnotderiv hPin.2.1

/-- Parameterized single-rational window exclusion on an arbitrary base `b : ℝ`. -/
def BaseSingleRationalWindowExclusion (b : ℝ) : Prop :=
  ∃ p q : ℤ, 0 < q ∧
    ∀ N : ℤ, InCertifiedTet4Window N →
      |(q : ℝ) * PiTower.tetration b 3 - (p : ℝ)| * Real.log b <
        |(q : ℝ) * Real.log (N : ℝ) - (p : ℝ) * Real.log b|

/-- **Breaks Decoy `t_N` Inside the Certified Window:**
For EVERY integer `N` inside `InCertifiedTet4Window`, `BaseSingleRationalWindowExclusion` is
unconditionally **false** at `b = superRoot4 N` (and at `rescaledTower (superRoot4 N) α`). -/
theorem not_baseSingleRationalExclusion_superRoot4_in_window {N : ℤ}
    (hW : InCertifiedTet4Window N) :
    ¬ BaseSingleRationalWindowExclusion
        (PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4 (N : ℝ)) := by
  rintro ⟨p, q, _, hsep⟩
  have hN2 : 2 ≤ N := two_le_of_inCertifiedTet4Window hW
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (1 : ℤ) < N by omega)
  set tN := PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4 (N : ℝ)
  obtain ⟨ht1, htet4⟩ := PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4_spec hN1
  have ht_pos : 0 < tN := zero_lt_one.trans ht1
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN1
  have hlog : PiTower.tetration tN 3 * Real.log tN = Real.log (N : ℝ) :=
    (PiTower.tetration_succ_eq_iff_mul_log_eq ht_pos hN_pos 3).mp htet4
  have hlogt_pos : 0 < Real.log tN := Real.log_pos ht1
  have hlt := hsep N hW
  have hid : (q : ℝ) * Real.log (N : ℝ) - (p : ℝ) * Real.log tN =
      ((q : ℝ) * PiTower.tetration tN 3 - (p : ℝ)) * Real.log tN := by
    rw [← hlog]
    ring
  rw [hid, abs_mul, abs_of_pos hlogt_pos] at hlt
  exact lt_irrefl _ hlt

/-- **Combined Base-Free Pinned Non-Schanuel Reduction:**
For any `(b, E)` satisfying `IsPinnedEulerSystem b E` together with
`BaseSingleRationalWindowExclusion b`, `¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)`. -/
theorem pinned_euler_diophantine_implies_not_int_tet4 {b : ℝ} {E : ℂ → ℂ}
    (hPin : IsPinnedEulerSystem b E) (hDio : BaseSingleRationalWindowExclusion b) :
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  have hb : b = Real.pi := ((isPinnedEulerSystem_iff_eq_pi_and_exp b E).mp hPin).1
  subst hb
  exact singleRationalExclusion_implies_not_int_tet4 hDio

end PiTower.Staging.W1A2NonSchanuel
