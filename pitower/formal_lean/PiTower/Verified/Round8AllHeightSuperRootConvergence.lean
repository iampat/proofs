import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.IntermediateValue
import PiTower.Verified.Defs
import PiTower.Verified.IntervalBounds
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds
import PiTower.Verified.Round8Height2SuperRootTranscendence

/-!
# Round 8 Wave 9 (`w9_b3_all_height_superroot_convergence`): All-Height Super-Root Hierarchy, Exact Shell–Thron Phase-Transition Limit Theorem, and Height-3 Irrationality Classification

Track B worker W9-B3, formalizing **unconditionally in Lean 4** (complete proofs, standard axioms
`{propext, Classical.choice, Quot.sound}` only):

1. **Part 1 — General All-Height Super-Root `superRoot (h N : ℕ) : ℝ` (`h ≥ 1`, `N ≥ 2`):**
   - `tetration_strictMonoOn_Ici_one` and `tetration_continuousOn_Ici_one` for every `h ≥ 1`,
     along with `tetration_one_base` (`PiTower.tetration 1 h = 1`) and `nat_le_tetration`
     (`(N : ℝ) ≤ PiTower.tetration (N : ℝ) h`).
   - `superRoot (h N : ℕ) : ℝ` defined via `ExistsUnique.choose` for `1 ≤ h` and `2 ≤ N`,
     satisfying `one_lt_superRoot`, `tetration_superRoot`, `superRoot_unique`,
     `lt_superRoot_iff`, `superRoot_lt_iff`, `le_superRoot_iff`, `superRoot_le_iff`.
   - Strict monotonicity in both parameters:
     - `superRoot_strictAnti_height`: `superRoot (h + 1) N < superRoot h N` (`1 ≤ h`, `2 ≤ N`)
       and `superRoot_strictAnti_height_of_lt` (`1 ≤ h₁ < h₂`).
     - `superRoot_strictMono_target`: `superRoot h M < superRoot h N` (`1 ≤ h`, `2 ≤ M < N`).

2. **Part 2 — Exact Shell–Thron Phase-Transition Limit Theorem (`N = 2` vs `N ≥ 3`):**
   - `tetration_sqrt2_lt_two` & `tendsto_tetration_sqrt2`:
     `∀ h, PiTower.tetration (Real.sqrt 2) h < 2` and `PiTower.tetration (Real.sqrt 2) h → 2`.
   - `tetration_eta_lt_e` & `tendsto_tetration_eta`: for `η = Real.exp (Real.exp (-1))` (`= e^(1/e)`),
     `∀ h, PiTower.tetration η h < Real.exp 1` and `PiTower.tetration η h → Real.exp 1`.
   - `tendsto_tetration_atTop_of_gt_eta`: for ANY `x > Real.exp (Real.exp (-1))`,
     `PiTower.tetration x h → +∞` (`Filter.atTop`).
   - `tendsto_superRoot_two`: `∀ h ≥ 1, Real.sqrt 2 < superRoot h 2` and
     `superRoot h 2 → Real.sqrt 2`.
   - `tendsto_superRoot_of_three_le`: for EVERY `N ≥ 3`,
     `∀ h ≥ 1, Real.exp (Real.exp (-1)) < superRoot h N` and
     `superRoot h N → Real.exp (Real.exp (-1))`.
   - `tendsto_superRoot_atTop`: unified phase-transition limit dichotomy across all `N ≥ 2`.
   - `shell_thron_crossing_two_vs_three_le`: sharp crossing theorem showing
     `Real.exp (Real.exp (-1)) < superRoot 4 2` while `superRoot 5 2 < Real.exp (Real.exp (-1))`,
     contrasted with `Real.exp (Real.exp (-1)) < superRoot h N` for all `N ≥ 3` and `h ≥ 1`.

3. **Part 3 — Height-3 Super-Root Irrationality Classification & O3 Controls:**
   - `irrational_superRoot_three_iff`: for all `N ≥ 2`,
     `Irrational (superRoot 3 N) ↔ ¬ ∃ k : ℕ, 2 ≤ k ∧ PiTower.tetration (k : ℝ) 3 = (N : ℝ)`,
     specializing to `irrational_superRoot_three_two : Irrational (superRoot 3 2)`.
   - Mandatory O3 positive controls:
     `o3_superRoot_one_eq_self`, `o3_superRoot_two_four_eq_two`,
     `o3_superRoot_three_sixteen_eq_two`, and `o3_superRoot_four_65536_eq_two`.
-/

namespace PiTower.Round8AllHeightSuperRootConvergence

open Filter Topology Finset

/-! ## Part 1: General All-Height Super-Root `superRoot h N` -/

/-- `PiTower.tetration 1 h = 1` for every height `h : ℕ`. -/
theorem tetration_one_base (h : ℕ) : PiTower.tetration (1 : ℝ) h = 1 :=
  PiTower.MoonshotSuperRootDichotomyAndBounds.tetration_one_base h

/-- Strict monotonicity of `x ↦ PiTower.tetration x h` on `[1, ∞)` for every height `h ≥ 1`. -/
theorem tetration_strictMonoOn_Ici_one (h : ℕ) (hh : 1 ≤ h) :
    StrictMonoOn (fun x : ℝ => PiTower.tetration x h) (Set.Ici 1) :=
  PiTower.MoonshotSuperRootDichotomyAndBounds.tetration_strictMonoOn_Ici_one h hh

/-- Continuity of `x ↦ PiTower.tetration x h` on `[1, ∞)` for every height `h : ℕ`. -/
theorem tetration_continuousOn_Ici_one (h : ℕ) :
    ContinuousOn (fun x : ℝ => PiTower.tetration x h) (Set.Ici 1) :=
  (PiTower.MoonshotSuperRootDichotomyAndBounds.continuousOn_tetration_Ioi_zero h).mono
    (Set.Ici_subset_Ioi.mpr zero_lt_one)

/-- For every `x ≥ 1` and `h ≥ 1`, `x ≤ PiTower.tetration x h`. -/
theorem le_tetration_self {x : ℝ} (hx : 1 ≤ x) {h : ℕ} (hh : 1 ≤ h) :
    x ≤ PiTower.tetration x h := by
  rcases eq_or_lt_of_le hx with rfl | hx1
  · rw [tetration_one_base]
  · have hmono := (PiTower.tetration_strictMono_nat hx1).monotone hh
    simpa only [PiTower.tetration_one] using hmono

/-- For every `N ≥ 2` and `h ≥ 1`, `(N : ℝ) ≤ PiTower.tetration (N : ℝ) h`. -/
theorem nat_le_tetration {N h : ℕ} (hN : 2 ≤ N) (hh : 1 ≤ h) :
    (N : ℝ) ≤ PiTower.tetration (N : ℝ) h :=
  le_tetration_self (by exact_mod_cast (show 1 ≤ N by omega)) hh

/-- For every `x > 1`, `h ↦ PiTower.tetration x h` is monotone on `ℕ`. -/
theorem tetration_monotone_nat {x : ℝ} (hx : 1 < x) : Monotone (PiTower.tetration x) :=
  (PiTower.tetration_strictMono_nat hx).monotone

/-- For every `x > 1` and `h : ℕ`, `1 ≤ PiTower.tetration x h`. -/
theorem one_le_tetration {x : ℝ} (hx : 1 < x) (h : ℕ) : 1 ≤ PiTower.tetration x h := by
  simpa only [PiTower.tetration_zero] using tetration_monotone_nat hx (Nat.zero_le h)

/-- Existence and uniqueness of a real super-root `x > 1` with `PiTower.tetration x h = y`
for all `h ≥ 1` and `y > 1`. -/
theorem existsUnique_superRoot {h : ℕ} (hh : 1 ≤ h) {y : ℝ} (hy : 1 < y) :
    ∃! x : ℝ, 1 < x ∧ PiTower.tetration x h = y :=
  PiTower.MoonshotSuperRootDichotomyAndBounds.existsUnique_superRoot hh hy

/-- The unique real all-height super-root `superRoot h N > 1` satisfying
`PiTower.tetration (superRoot h N) h = N` for `h ≥ 1` and `N ≥ 2` (and `1` otherwise). -/
noncomputable def superRoot (h N : ℕ) : ℝ :=
  if hc : 1 ≤ h ∧ 2 ≤ N then
    Classical.choose
      (existsUnique_superRoot hc.1 (y := (N : ℝ)) (by exact_mod_cast (show 1 < N by omega))).exists
  else 1

private theorem superRoot_spec {h N : ℕ} (hh : 1 ≤ h) (hN : 2 ≤ N) :
    1 < superRoot h N ∧ PiTower.tetration (superRoot h N) h = (N : ℝ) := by
  have hc : 1 ≤ h ∧ 2 ≤ N := ⟨hh, hN⟩
  simp only [superRoot, hc]
  exact Classical.choose_spec
    (existsUnique_superRoot hh (y := (N : ℝ)) (by exact_mod_cast (show 1 < N by omega))).exists

/-- For `h ≥ 1` and `N ≥ 2`, `1 < superRoot h N`. -/
theorem one_lt_superRoot {h N : ℕ} (hh : 1 ≤ h) (hN : 2 ≤ N) : 1 < superRoot h N :=
  (superRoot_spec hh hN).1

/-- For `h ≥ 1` and `N ≥ 2`, `PiTower.tetration (superRoot h N) h = (N : ℝ)`. -/
theorem tetration_superRoot {h N : ℕ} (hh : 1 ≤ h) (hN : 2 ≤ N) :
    PiTower.tetration (superRoot h N) h = (N : ℝ) :=
  (superRoot_spec hh hN).2

/-- Uniqueness of `superRoot h N` on `(1, ∞)` for `h ≥ 1` and `N ≥ 2`. -/
theorem superRoot_unique {h N : ℕ} (hh : 1 ≤ h) (hN : 2 ≤ N) {x : ℝ} (hx : 1 < x)
    (hxeq : PiTower.tetration x h = (N : ℝ)) : x = superRoot h N := by
  obtain ⟨hs1, hseq⟩ := superRoot_spec hh hN
  exact (tetration_strictMonoOn_Ici_one h hh).injOn hx.le hs1.le (hxeq.trans hseq.symm)

/-- Order characterization: for `a ≥ 1`, `a < superRoot h N ↔ PiTower.tetration a h < N`. -/
theorem lt_superRoot_iff {h N : ℕ} (hh : 1 ≤ h) (hN : 2 ≤ N) {a : ℝ} (ha : 1 ≤ a) :
    a < superRoot h N ↔ PiTower.tetration a h < (N : ℝ) := by
  obtain ⟨hs1, hseq⟩ := superRoot_spec hh hN
  have hmono := tetration_strictMonoOn_Ici_one h hh
  constructor
  · intro ha_lt
    rw [← hseq]
    exact hmono ha hs1.le ha_lt
  · intro htet_lt
    by_contra hle
    push Not at hle
    have hge : (N : ℝ) ≤ PiTower.tetration a h := by
      rw [← hseq]
      exact hmono.monotoneOn hs1.le ha hle
    linarith

/-- Order characterization: for `a ≥ 1`, `superRoot h N < a ↔ N < PiTower.tetration a h`. -/
theorem superRoot_lt_iff {h N : ℕ} (hh : 1 ≤ h) (hN : 2 ≤ N) {a : ℝ} (ha : 1 ≤ a) :
    superRoot h N < a ↔ (N : ℝ) < PiTower.tetration a h := by
  obtain ⟨hs1, hseq⟩ := superRoot_spec hh hN
  have hmono := tetration_strictMonoOn_Ici_one h hh
  constructor
  · intro hs_lt
    rw [← hseq]
    exact hmono hs1.le ha hs_lt
  · intro htet_gt
    by_contra hle
    push Not at hle
    have hge : PiTower.tetration a h ≤ (N : ℝ) := by
      rw [← hseq]
      exact hmono.monotoneOn ha hs1.le hle
    linarith

/-- Order characterization: for `a ≥ 1`, `a ≤ superRoot h N ↔ PiTower.tetration a h ≤ N`. -/
theorem le_superRoot_iff {h N : ℕ} (hh : 1 ≤ h) (hN : 2 ≤ N) {a : ℝ} (ha : 1 ≤ a) :
    a ≤ superRoot h N ↔ PiTower.tetration a h ≤ (N : ℝ) := by
  rw [← not_lt, superRoot_lt_iff hh hN ha, not_lt]

/-- Order characterization: for `a ≥ 1`, `superRoot h N ≤ a ↔ N ≤ PiTower.tetration a h`. -/
theorem superRoot_le_iff {h N : ℕ} (hh : 1 ≤ h) (hN : 2 ≤ N) {a : ℝ} (ha : 1 ≤ a) :
    superRoot h N ≤ a ↔ (N : ℝ) ≤ PiTower.tetration a h := by
  rw [← not_lt, lt_superRoot_iff hh hN ha, not_lt]

/-- `superRoot 1 N = N` for every `N ≥ 2`. -/
theorem superRoot_one {N : ℕ} (hN : 2 ≤ N) : superRoot 1 N = (N : ℝ) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  exact (superRoot_unique le_rfl hN hN1 (PiTower.tetration_one (N : ℝ))).symm

/-- `superRoot 2 N = superRoot2 N` for every `N ≥ 2`. -/
theorem superRoot_two_eq_superRoot2 {N : ℕ} (hN : 2 ≤ N) :
    superRoot 2 N = PiTower.Round8Height2SuperRootTranscendence.superRoot2 N := by
  obtain ⟨h1, h2⟩ := PiTower.Round8Height2SuperRootTranscendence.superRoot2_spec hN
  exact (superRoot_unique (by decide) hN h1 (by simpa [PiTower.tetration_two] using h2)).symm

/-- `superRoot 3 N = superRoot3 N` for every `N ≥ 2`. -/
theorem superRoot_three_eq_superRoot3 {N : ℕ} (hN : 2 ≤ N) :
    superRoot 3 N = PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot3 (N : ℝ) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  obtain ⟨h1, h2⟩ := PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot3_spec hN1
  exact (superRoot_unique (by decide) hN h1 h2).symm

/-- `superRoot 4 N = superRoot4 N` for every `N ≥ 2`. -/
theorem superRoot_four_eq_superRoot4 {N : ℕ} (hN : 2 ≤ N) :
    superRoot 4 N = PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4 (N : ℝ) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  obtain ⟨h1, h2⟩ := PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4_spec hN1
  exact (superRoot_unique (by decide) hN h1 h2).symm

/-- Strict anti-monotonicity in height: for `2 ≤ N` and `1 ≤ h`,
`superRoot (h + 1) N < superRoot h N`. -/
theorem superRoot_strictAnti_height {h N : ℕ} (hh : 1 ≤ h) (hN : 2 ≤ N) :
    superRoot (h + 1) N < superRoot h N := by
  obtain ⟨hs1, hseq⟩ := superRoot_spec (by omega : 1 ≤ h + 1) hN
  rw [lt_superRoot_iff hh hN hs1.le]
  calc PiTower.tetration (superRoot (h + 1) N) h
      < PiTower.tetration (superRoot (h + 1) N) (h + 1) := PiTower.tetration_lt_succ hs1 h
    _ = (N : ℝ) := hseq

/-- Strict anti-monotonicity in height for arbitrary `1 ≤ h₁ < h₂`:
`superRoot h₂ N < superRoot h₁ N`. -/
theorem superRoot_strictAnti_height_of_lt {h₁ h₂ N : ℕ} (hh₁ : 1 ≤ h₁) (hlt : h₁ < h₂)
    (hN : 2 ≤ N) : superRoot h₂ N < superRoot h₁ N := by
  obtain ⟨hs1, hseq⟩ := superRoot_spec (lt_of_le_of_lt hh₁ hlt).le hN
  rw [lt_superRoot_iff hh₁ hN hs1.le]
  calc PiTower.tetration (superRoot h₂ N) h₁
      < PiTower.tetration (superRoot h₂ N) h₂ := PiTower.tetration_strictMono_nat hs1 hlt
    _ = (N : ℝ) := hseq

/-- Strict monotonicity in target: for `1 ≤ h` and `2 ≤ M < N`,
`superRoot h M < superRoot h N`. -/
theorem superRoot_strictMono_target {h M N : ℕ} (hh : 1 ≤ h) (hM : 2 ≤ M) (hMN : M < N) :
    superRoot h M < superRoot h N := by
  obtain ⟨hs1, hseq⟩ := superRoot_spec hh hM
  rw [lt_superRoot_iff hh (by omega : 2 ≤ N) hs1.le, hseq]
  exact_mod_cast hMN


/-! ## Part 2: Exact Shell–Thron Phase-Transition Limit Theorem -/

section ShellThron

private theorem sqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by
  exact Real.sqrt_pos.mpr (by norm_num)

private theorem one_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem sqrt2_rpow_two : (Real.sqrt 2) ^ (2 : ℝ) = 2 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt (by norm_num)]

private theorem log_sqrt2_eq : Real.log (Real.sqrt 2) = Real.log 2 / 2 := by
  rw [Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
  ring

/-- For every `h : ℕ`, `PiTower.tetration (Real.sqrt 2) h < 2`. -/
theorem tetration_sqrt2_lt_two : ∀ h : ℕ, PiTower.tetration (Real.sqrt 2) h < 2
  | 0 => by simp
  | h + 1 => by
    rw [PiTower.tetration_succ]
    calc (Real.sqrt 2) ^ PiTower.tetration (Real.sqrt 2) h
        < (Real.sqrt 2) ^ (2 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_sqrt2 (tetration_sqrt2_lt_two h)
      _ = 2 := sqrt2_rpow_two

private theorem two_mul_log_sub_mul_log_two_strictMono :
    StrictMonoOn (fun y : ℝ => 2 * Real.log y - y * Real.log 2) (Set.Ioc 0 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 2) ?_ ?_
  · refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_const.mul (Real.continuousOn_log.mono fun y hy => ne_of_gt hy.1)
    · exact continuousOn_id.mul continuousOn_const
  · intro y hy
    rw [interior_Ioc] at hy
    have hy_pos : 0 < y := hy.1
    have hy_lt2 : y < 2 := hy.2
    have hlog2_lt1 : Real.log 2 < 1 := by
      have h := Real.log_lt_sub_one_of_pos (x := (2 : ℝ)) (by norm_num) (by norm_num)
      linarith
    have hd1 : HasDerivAt (fun t : ℝ => 2 * Real.log t) (2 * y⁻¹) y :=
      (Real.hasDerivAt_log hy_pos.ne').const_mul 2
    have hd2 : HasDerivAt (fun t : ℝ => t * Real.log 2) (1 * Real.log 2) y :=
      (hasDerivAt_id y).mul_const (Real.log 2)
    have hd : HasDerivAt (fun t : ℝ => 2 * Real.log t - t * Real.log 2) (2 * y⁻¹ - 1 * Real.log 2) y :=
      hd1.sub hd2
    rw [hd.deriv]
    have hy_inv : 1 < 2 * y⁻¹ := by
      rw [← div_eq_mul_inv, one_lt_div hy_pos]
      exact hy_lt2
    linarith

private theorem log_le_mul_log_sqrt2_of_Ioc {y : ℝ} (hy0 : 0 < y) (hy2 : y ≤ 2) :
    Real.log y ≤ y * Real.log (Real.sqrt 2) := by
  have hle := two_mul_log_sub_mul_log_two_strictMono.monotoneOn
    ⟨hy0, hy2⟩ ⟨by norm_num, le_rfl⟩ hy2
  rw [log_sqrt2_eq]
  linarith

private theorem eq_two_of_sqrt2_rpow_eq_self {y : ℝ} (hy0 : 0 < y) (hy2 : y ≤ 2)
    (heq : (Real.sqrt 2) ^ y = y) : y = 2 := by
  have hlog := congrArg Real.log heq
  rw [Real.log_rpow sqrt2_pos, log_sqrt2_eq] at hlog
  have hzero : 2 * Real.log y - y * Real.log 2 = 2 * Real.log 2 - 2 * Real.log 2 := by
    linarith
  exact two_mul_log_sub_mul_log_two_strictMono.injOn ⟨hy0, hy2⟩ ⟨by norm_num, le_rfl⟩ hzero

/-- `PiTower.tetration (Real.sqrt 2) h → 2` as `h → ∞`. -/
theorem tendsto_tetration_sqrt2 :
    Filter.Tendsto (fun h : ℕ => PiTower.tetration (Real.sqrt 2) h) Filter.atTop (nhds 2) := by
  let f : ℕ → ℝ := fun h => PiTower.tetration (Real.sqrt 2) h
  have hmono : Monotone f := tetration_monotone_nat one_lt_sqrt2
  have hle2 : ∀ h : ℕ, f h ≤ 2 := fun h => (tetration_sqrt2_lt_two h).le
  have hbdd : BddAbove (Set.range f) := ⟨2, by rintro _ ⟨h, rfl⟩; exact hle2 h⟩
  set L : ℝ := ⨆ h, f h
  have hL_tend : Filter.Tendsto f Filter.atTop (nhds L) := tendsto_atTop_ciSup hmono hbdd
  have hL_le2 : L ≤ 2 := ciSup_le hle2
  have hL_pos : 0 < L := by
    have h0 : f 0 ≤ L := le_ciSup hbdd 0
    have hf0 : f 0 = 1 := PiTower.tetration_zero _
    linarith
  have hshift : Filter.Tendsto (fun h => f (h + 1)) Filter.atTop (nhds L) :=
    (tendsto_add_atTop_iff_nat 1).mpr hL_tend
  have hcont : ContinuousAt (fun y : ℝ => (Real.sqrt 2) ^ y) L :=
    ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl sqrt2_pos.ne')
  have hrpow_tend : Filter.Tendsto (fun h => f (h + 1)) Filter.atTop (nhds ((Real.sqrt 2) ^ L)) := by
    simpa only [f, PiTower.tetration_succ, Function.comp_def] using hcont.tendsto.comp hL_tend
  have hfix : (Real.sqrt 2) ^ L = L := tendsto_nhds_unique hrpow_tend hshift
  have hL_eq2 : L = 2 := eq_two_of_sqrt2_rpow_eq_self hL_pos hL_le2 hfix
  rwa [hL_eq2] at hL_tend

private theorem one_lt_eta : (1 : ℝ) < Real.exp (Real.exp (-1)) :=
  Real.one_lt_exp_iff.mpr (Real.exp_pos (-1))

private theorem eta_pos : (0 : ℝ) < Real.exp (Real.exp (-1)) :=
  Real.exp_pos _

private theorem eta_rpow_exp_one :
    (Real.exp (Real.exp (-1))) ^ (Real.exp 1) = Real.exp 1 := by
  rw [Real.rpow_def_of_pos eta_pos, Real.log_exp, ← Real.exp_add]
  simp

/-- For every `h : ℕ`, `PiTower.tetration (Real.exp (Real.exp (-1))) h < Real.exp 1`. -/
theorem tetration_eta_lt_e :
    ∀ h : ℕ, PiTower.tetration (Real.exp (Real.exp (-1))) h < Real.exp 1
  | 0 => by
    rw [PiTower.tetration_zero]
    exact Real.one_lt_exp_iff.mpr one_pos
  | h + 1 => by
    rw [PiTower.tetration_succ]
    calc (Real.exp (Real.exp (-1))) ^ PiTower.tetration (Real.exp (Real.exp (-1))) h
        < (Real.exp (Real.exp (-1))) ^ (Real.exp 1) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_eta (tetration_eta_lt_e h)
      _ = Real.exp 1 := eta_rpow_exp_one

private theorem log_le_mul_exp_neg_one {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ y * Real.exp (-1) := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hy (Real.exp_pos (-1)))
  rw [Real.log_mul hy.ne' (Real.exp_pos (-1)).ne', Real.log_exp] at h
  linarith

private theorem eq_exp_one_of_eta_rpow_eq_self {y : ℝ} (hy : 0 < y)
    (heq : (Real.exp (Real.exp (-1))) ^ y = y) : y = Real.exp 1 := by
  have hlog := congrArg Real.log heq
  rw [Real.log_rpow eta_pos, Real.log_exp] at hlog
  have hprod : y * Real.exp (-1) = 1 := by
    by_contra hne
    have hlt := Real.log_lt_sub_one_of_pos (mul_pos hy (Real.exp_pos (-1))) hne
    rw [Real.log_mul hy.ne' (Real.exp_pos (-1)).ne', Real.log_exp] at hlt
    linarith
  calc y = y * (Real.exp (-1) * Real.exp 1) := by
          rw [← Real.exp_add]; simp
    _ = (y * Real.exp (-1)) * Real.exp 1 := by ring
    _ = Real.exp 1 := by rw [hprod, one_mul]

/-- `PiTower.tetration (Real.exp (Real.exp (-1))) h → Real.exp 1` as `h → ∞`. -/
theorem tendsto_tetration_eta :
    Filter.Tendsto (fun h : ℕ => PiTower.tetration (Real.exp (Real.exp (-1))) h)
      Filter.atTop (nhds (Real.exp 1)) := by
  let η : ℝ := Real.exp (Real.exp (-1))
  let f : ℕ → ℝ := fun h => PiTower.tetration η h
  have hmono : Monotone f := tetration_monotone_nat one_lt_eta
  have hle_e : ∀ h : ℕ, f h ≤ Real.exp 1 := fun h => (tetration_eta_lt_e h).le
  have hbdd : BddAbove (Set.range f) := ⟨Real.exp 1, by rintro _ ⟨h, rfl⟩; exact hle_e h⟩
  set L : ℝ := ⨆ h, f h
  have hL_tend : Filter.Tendsto f Filter.atTop (nhds L) := tendsto_atTop_ciSup hmono hbdd
  have hL_pos : 0 < L := by
    have h0 : f 0 ≤ L := le_ciSup hbdd 0
    have hf0 : f 0 = 1 := PiTower.tetration_zero _
    linarith
  have hshift : Filter.Tendsto (fun h => f (h + 1)) Filter.atTop (nhds L) :=
    (tendsto_add_atTop_iff_nat 1).mpr hL_tend
  have hcont : ContinuousAt (fun y : ℝ => η ^ y) L :=
    ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl eta_pos.ne')
  have hrpow_tend : Filter.Tendsto (fun h => f (h + 1)) Filter.atTop (nhds (η ^ L)) := by
    simpa only [f, PiTower.tetration_succ, Function.comp_def] using hcont.tendsto.comp hL_tend
  have hfix : η ^ L = L := tendsto_nhds_unique hrpow_tend hshift
  have hL_eq_e : L = Real.exp 1 := eq_exp_one_of_eta_rpow_eq_self hL_pos hfix
  rwa [hL_eq_e] at hL_tend

/-- **Shell–Thron Divergence Theorem:** For EVERY `x > Real.exp (Real.exp (-1))`,
`PiTower.tetration x h → +∞` as `h → ∞`. -/
theorem tendsto_tetration_atTop_of_gt_eta {x : ℝ} (hx : Real.exp (Real.exp (-1)) < x) :
    Filter.Tendsto (fun h : ℕ => PiTower.tetration x h) Filter.atTop Filter.atTop := by
  have hx1 : 1 < x := lt_trans one_lt_eta hx
  have hx_pos : 0 < x := lt_trans zero_lt_one hx1
  have hlog_gt : Real.exp (-1) < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr hx
  set c : ℝ := Real.log x - Real.exp (-1)
  have hc_pos : 0 < c := sub_pos.mpr hlog_gt
  have hstep : ∀ y : ℝ, 1 ≤ y → (1 + c) * y ≤ x ^ y := by
    intro y hy1
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    have hlog_y : Real.log y ≤ y * Real.exp (-1) := log_le_mul_exp_neg_one hy_pos
    have hexp_ge : c ≤ y * Real.log x - Real.log y := by
      have hc_mul : c ≤ c * y := le_mul_of_one_le_right hc_pos.le hy1
      have hdiff : c * y = y * Real.log x - y * Real.exp (-1) := by dsimp [c]; ring
      linarith
    have hrpow_ge : (1 + c) ≤ x ^ y / y := by
      have h1 : 1 + c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
      have h2 : Real.exp c ≤ Real.exp (y * Real.log x - Real.log y) := Real.exp_le_exp.mpr hexp_ge
      have h3 : Real.exp (y * Real.log x - Real.log y) = x ^ y / y := by
        rw [Real.exp_sub, Real.exp_log hy_pos, Real.rpow_def_of_pos hx_pos, mul_comm]
      exact h1.trans (h2.trans_eq h3)
    exact (le_div_iff₀ hy_pos).mp hrpow_ge
  have hpow_le : ∀ h : ℕ, (1 + c) ^ h ≤ PiTower.tetration x h := by
    intro h
    induction h with
    | zero => simp
    | succ h ih =>
      rw [pow_succ', PiTower.tetration_succ]
      have hy1 : 1 ≤ PiTower.tetration x h := one_le_tetration hx1 h
      calc (1 + c) * (1 + c) ^ h
          ≤ (1 + c) * PiTower.tetration x h := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ x ^ PiTower.tetration x h := hstep _ hy1
  exact tendsto_atTop_mono hpow_le (tendsto_pow_atTop_atTop_of_one_lt (by linarith))

/-- For every `h ≥ 1`, `Real.sqrt 2 < superRoot h 2`. -/
theorem sqrt2_lt_superRoot_two {h : ℕ} (hh : 1 ≤ h) :
    Real.sqrt 2 < superRoot h 2 := by
  rw [lt_superRoot_iff hh (by decide) one_lt_sqrt2.le]
  exact tetration_sqrt2_lt_two h

/-- **Shell–Thron Convergence at `N = 2`:**
`∀ h ≥ 1, Real.sqrt 2 < superRoot h 2` AND `superRoot h 2 → Real.sqrt 2` as `h → ∞`. -/
theorem tendsto_superRoot_two :
    (∀ h : ℕ, 1 ≤ h → Real.sqrt 2 < superRoot h 2) ∧
      Filter.Tendsto (fun h : ℕ => superRoot h 2) Filter.atTop (nhds (Real.sqrt 2)) := by
  refine ⟨fun h hh => sqrt2_lt_superRoot_two hh, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let x : ℝ := Real.sqrt 2 + ε
  have hx_gt : Real.sqrt 2 < x := by dsimp [x]; linarith
  have hx1 : 1 < x := lt_trans one_lt_sqrt2 hx_gt
  have hx_pos : 0 < x := lt_trans zero_lt_one hx1
  set c : ℝ := Real.log x - Real.log (Real.sqrt 2)
  have hc_pos : 0 < c := sub_pos.mpr (Real.log_lt_log sqrt2_pos hx_gt)
  have hstep : ∀ y : ℝ, 1 ≤ y → y ≤ 2 → (1 + c) * y ≤ x ^ y := by
    intro y hy1 hy2
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    have hlog_y : Real.log y ≤ y * Real.log (Real.sqrt 2) := log_le_mul_log_sqrt2_of_Ioc hy_pos hy2
    have hexp_ge : c ≤ y * Real.log x - Real.log y := by
      have hc_mul : c ≤ c * y := le_mul_of_one_le_right hc_pos.le hy1
      have hdiff : c * y = y * Real.log x - y * Real.log (Real.sqrt 2) := by dsimp [c]; ring
      linarith
    have hrpow_ge : (1 + c) ≤ x ^ y / y := by
      have h1 : 1 + c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
      have h2 : Real.exp c ≤ Real.exp (y * Real.log x - Real.log y) := Real.exp_le_exp.mpr hexp_ge
      have h3 : Real.exp (y * Real.log x - Real.log y) = x ^ y / y := by
        rw [Real.exp_sub, Real.exp_log hy_pos, Real.rpow_def_of_pos hx_pos, mul_comm]
      exact h1.trans (h2.trans_eq h3)
    exact (le_div_iff₀ hy_pos).mp hrpow_ge
  have hex_gt2 : ∃ H : ℕ, 2 < PiTower.tetration x H := by
    by_contra hno
    push Not at hno
    have hpow_le : ∀ h : ℕ, (1 + c) ^ h ≤ PiTower.tetration x h := by
      intro h
      induction h with
      | zero => simp
      | succ h ih =>
        rw [pow_succ', PiTower.tetration_succ]
        have hy1 : 1 ≤ PiTower.tetration x h := one_le_tetration hx1 h
        calc (1 + c) * (1 + c) ^ h
            ≤ (1 + c) * PiTower.tetration x h := mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ x ^ PiTower.tetration x h := hstep _ hy1 (hno h)
    have hbound : ∀ h : ℕ, (1 + c) ^ h ≤ 2 := fun h => (hpow_le h).trans (hno h)
    have htend : Filter.Tendsto (fun h : ℕ => (1 + c) ^ h) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by linarith)
    obtain ⟨H, hH⟩ := (Filter.tendsto_atTop_atTop.mp htend) 3
    have := hH H le_rfl
    linarith [hbound H]
  obtain ⟨H, hH⟩ := hex_gt2
  refine ⟨max H 1, fun h hh => ?_⟩
  have hh1 : 1 ≤ h := le_trans (le_max_right H 1) hh
  have hhH : H ≤ h := le_trans (le_max_left H 1) hh
  have htet_gt2 : (2 : ℝ) < PiTower.tetration x h :=
    lt_of_lt_of_le hH (tetration_monotone_nat hx1 hhH)
  have hsr_lt : superRoot h 2 < x :=
    (superRoot_lt_iff hh1 (by decide) hx1.le).mpr (by simpa using htet_gt2)
  have hsr_gt : Real.sqrt 2 < superRoot h 2 := sqrt2_lt_superRoot_two hh1
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsr_gt)]
  linarith

/-- For every `N ≥ 3` and every `h ≥ 1`, `Real.exp (Real.exp (-1)) < superRoot h N`. -/
theorem eta_lt_superRoot_of_three_le {N h : ℕ} (hN : 3 ≤ N) (hh : 1 ≤ h) :
    Real.exp (Real.exp (-1)) < superRoot h N := by
  rw [lt_superRoot_iff hh (by omega : 2 ≤ N) one_lt_eta.le]
  have he_lt3 : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h3_leN : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact lt_of_lt_of_le (lt_trans (tetration_eta_lt_e h) he_lt3) h3_leN

/-- **Shell–Thron Convergence for EVERY `N ≥ 3`:**
`∀ h ≥ 1, Real.exp (Real.exp (-1)) < superRoot h N` AND
`superRoot h N → Real.exp (Real.exp (-1))` as `h → ∞`. -/
theorem tendsto_superRoot_of_three_le {N : ℕ} (hN : 3 ≤ N) :
    (∀ h : ℕ, 1 ≤ h → Real.exp (Real.exp (-1)) < superRoot h N) ∧
      Filter.Tendsto (fun h : ℕ => superRoot h N) Filter.atTop
        (nhds (Real.exp (Real.exp (-1)))) := by
  refine ⟨fun h hh => eta_lt_superRoot_of_three_le hN hh, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := Real.exp (Real.exp (-1))
  let x : ℝ := η + ε
  have hx_gt : η < x := by dsimp [x]; linarith
  have hx1 : 1 < x := lt_trans one_lt_eta hx_gt
  have htend := tendsto_tetration_atTop_of_gt_eta hx_gt
  obtain ⟨H, hH⟩ := Filter.tendsto_atTop_atTop.mp htend ((N : ℝ) + 1)
  refine ⟨max H 1, fun h hh => ?_⟩
  have hh1 : 1 ≤ h := le_trans (le_max_right H 1) hh
  have hhH : H ≤ h := le_trans (le_max_left H 1) hh
  have htet_gt : (N : ℝ) < PiTower.tetration x h := by linarith [hH h hhH]
  have hsr_lt : superRoot h N < x :=
    (superRoot_lt_iff hh1 (by omega : 2 ≤ N) hx1.le).mpr htet_gt
  have hsr_gt : η < superRoot h N := eta_lt_superRoot_of_three_le hN hh1
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsr_gt)]
  linarith

/-- **Unified All-Height Super-Root Limit Dichotomy (`N = 2` vs `N ≥ 3`):**
For every `N ≥ 2`:
- if `N = 2`, `superRoot h 2` decreases strictly from above to `Real.sqrt 2`;
- if `3 ≤ N`, `superRoot h N` decreases strictly from above to `Real.exp (Real.exp (-1))`. -/
theorem tendsto_superRoot_atTop (N : ℕ) (hN : 2 ≤ N) :
    (N = 2 →
      (∀ h : ℕ, 1 ≤ h → Real.sqrt 2 < superRoot h 2) ∧
        Filter.Tendsto (fun h : ℕ => superRoot h 2) Filter.atTop (nhds (Real.sqrt 2))) ∧
    (3 ≤ N →
      (∀ h : ℕ, 1 ≤ h → Real.exp (Real.exp (-1)) < superRoot h N) ∧
        Filter.Tendsto (fun h : ℕ => superRoot h N) Filter.atTop
          (nhds (Real.exp (Real.exp (-1))))) :=
  ⟨fun h2 => by subst h2; exact tendsto_superRoot_two,
   fun h3 => tendsto_superRoot_of_three_le h3⟩

/-! ### Sharp `N = 2` vs `N ≥ 3` Crossing Theorem Between Heights 4 and 5 -/

private theorem eta_lt_1446_div_1000 : Real.exp (Real.exp (-1)) < (1446 / 1000 : ℝ) := by
  have he_gt : (27182818 / 10000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_neg_lt : Real.exp (-1) < (36788 / 100000 : ℝ) := by
    rw [Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ < (27182818 / 10000000 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) he_gt
    linarith
  have h1 : Real.exp (Real.exp (-1)) < Real.exp (36788 / 100000 : ℝ) :=
    Real.exp_lt_exp.mpr hexp_neg_lt
  have h2 : Real.exp (36788 / 100000 : ℝ) ≤
      (∑ m ∈ range 6, (36788 / 100000 : ℝ) ^ m / m.factorial) +
        |(36788 / 100000 : ℝ)| ^ 6 * ((6 : ℕ).succ / ((6 : ℕ).factorial * 6)) :=
    (PiTower.exp_taylor_bounds (x := (36788 / 100000 : ℝ)) (by norm_num) (n := 6) (by decide)).2
  have h3 : (∑ m ∈ range 6, (36788 / 100000 : ℝ) ^ m / m.factorial) +
      |(36788 / 100000 : ℝ)| ^ 6 * ((6 : ℕ).succ / ((6 : ℕ).factorial * 6)) < (1446 / 1000 : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  linarith

private theorem one_four_four_lt_eta : (144 / 100 : ℝ) < Real.exp (Real.exp (-1)) := by
  have he_lt : Real.exp 1 < (2718281829 / 1000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hexp_neg_gt : (36787 / 100000 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg]
    have hinv : (2718281829 / 1000000000 : ℝ)⁻¹ < (Real.exp 1)⁻¹ :=
      inv_strictAnti₀ (Real.exp_pos 1) he_lt
    linarith
  have h1 : Real.exp (36787 / 100000 : ℝ) < Real.exp (Real.exp (-1)) :=
    Real.exp_lt_exp.mpr hexp_neg_gt
  have h2 : ∑ i ∈ range 5, (36787 / 100000 : ℝ) ^ i / i.factorial ≤
      Real.exp (36787 / 100000 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 5
  have h3 : (144 / 100 : ℝ) < ∑ i ∈ range 5, (36787 / 100000 : ℝ) ^ i / i.factorial := by
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  linarith

private theorem two_lt_tetration_144_div_100_five :
    (2 : ℝ) < PiTower.tetration (144 / 100 : ℝ) 5 := by
  have hxpos : (0 : ℝ) < 144 / 100 := by norm_num
  have hlog_raw := PiTower.log_ratio_bounds (a := (144 : ℝ)) (b := 100) (by norm_num) (by norm_num) 3
  have hlog_lo : (1823 / 5000 : ℝ) ≤ Real.log (144 / 100 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hlog_raw.1
  have htet2 : (169 / 100 : ℝ) ≤ PiTower.tetration (144 / 100 : ℝ) 2 := by
    rw [PiTower.tetration_exp_log hxpos 1, PiTower.tetration_one]
    have he : (144 / 100 : ℝ) * (1823 / 5000) ≤ (144 / 100 : ℝ) * Real.log (144 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_lo (by norm_num)
    have hs : (169 / 100 : ℝ) ≤
        ∑ i ∈ range 6, ((144 / 100 : ℝ) * (1823 / 5000)) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    exact hs.trans ((Real.sum_le_exp_of_nonneg (by norm_num) 6).trans (Real.exp_le_exp.mpr he))
  have htet3 : (37 / 20 : ℝ) ≤ PiTower.tetration (144 / 100 : ℝ) 3 := by
    rw [PiTower.tetration_exp_log hxpos 2]
    have he : (169 / 100 : ℝ) * (1823 / 5000) ≤
        PiTower.tetration (144 / 100 : ℝ) 2 * Real.log (144 / 100 : ℝ) :=
      mul_le_mul htet2 hlog_lo (by norm_num) (PiTower.tetration_nonneg hxpos 2)
    have hs : (37 / 20 : ℝ) ≤
        ∑ i ∈ range 6, ((169 / 100 : ℝ) * (1823 / 5000)) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    exact hs.trans ((Real.sum_le_exp_of_nonneg (by norm_num) 6).trans (Real.exp_le_exp.mpr he))
  have htet4 : (49 / 25 : ℝ) ≤ PiTower.tetration (144 / 100 : ℝ) 4 := by
    rw [PiTower.tetration_exp_log hxpos 3]
    have he : (37 / 20 : ℝ) * (1823 / 5000) ≤
        PiTower.tetration (144 / 100 : ℝ) 3 * Real.log (144 / 100 : ℝ) :=
      mul_le_mul htet3 hlog_lo (by norm_num) (PiTower.tetration_nonneg hxpos 3)
    have hs : (49 / 25 : ℝ) ≤
        ∑ i ∈ range 6, ((37 / 20 : ℝ) * (1823 / 5000)) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    exact hs.trans ((Real.sum_le_exp_of_nonneg (by norm_num) 6).trans (Real.exp_le_exp.mpr he))
  rw [PiTower.tetration_exp_log hxpos 4]
  have he : (49 / 25 : ℝ) * (1823 / 5000) ≤
      PiTower.tetration (144 / 100 : ℝ) 4 * Real.log (144 / 100 : ℝ) :=
    mul_le_mul htet4 hlog_lo (by norm_num) (PiTower.tetration_nonneg hxpos 4)
  have hs : (2 : ℝ) <
      ∑ i ∈ range 6, ((49 / 25 : ℝ) * (1823 / 5000)) ^ i / i.factorial := by
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  exact hs.trans_le ((Real.sum_le_exp_of_nonneg (by norm_num) 6).trans (Real.exp_le_exp.mpr he))

/-- **Sharp Shell–Thron Crossing Theorem (`N = 2` vs `N ≥ 3`):**
1. For `N = 2`, `superRoot h 2` crosses `e^(1/e) = Real.exp (Real.exp (-1))` strictly between
   heights `4` and `5`: `Real.exp (Real.exp (-1)) < superRoot 4 2` AND
   `superRoot 5 2 < Real.exp (Real.exp (-1))`.
2. In stark contrast, for EVERY `N ≥ 3` and EVERY `h ≥ 1`,
   `Real.exp (Real.exp (-1)) < superRoot h N` (it never crosses `e^(1/e)`). -/
theorem shell_thron_crossing_two_vs_three_le :
    (Real.exp (Real.exp (-1)) < superRoot 4 2 ∧
      superRoot 5 2 < Real.exp (Real.exp (-1))) ∧
    (∀ N : ℕ, 3 ≤ N → ∀ h : ℕ, 1 ≤ h → Real.exp (Real.exp (-1)) < superRoot h N) := by
  refine ⟨⟨?_, ?_⟩, fun N hN h hh => eta_lt_superRoot_of_three_le hN hh⟩
  · have h4 : (1446 / 1000 : ℝ) < superRoot 4 2 := by
      rw [superRoot_four_eq_superRoot4 (by decide)]
      exact PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4_two_bounds.1
    exact lt_trans eta_lt_1446_div_1000 h4
  · rw [superRoot_lt_iff (by decide) (by decide) one_lt_eta.le]
    have hmono := (tetration_strictMonoOn_Ici_one 5 (by decide))
      (by norm_num : (1 : ℝ) ≤ 144 / 100) one_lt_eta.le one_four_four_lt_eta
    exact lt_trans two_lt_tetration_144_div_100_five hmono

end ShellThron


/-! ## Part 3: Height-3 Super-Root `superRoot 3 N` Irrationality Classification & O3 Controls -/

/-- **Complete Height-3 Super-Root Irrationality Classification (`∀ N ≥ 2`):**
`superRoot 3 N` is irrational if and only if `N` is not of the form `PiTower.tetration k 3`
(`= k ^ (k ^ k)`) for an integer `k ≥ 2`. -/
theorem irrational_superRoot_three_iff (N : ℕ) (hN : 2 ≤ N) :
    Irrational (superRoot 3 N) ↔
      ¬ ∃ k : ℕ, 2 ≤ k ∧ PiTower.tetration (k : ℝ) 3 = (N : ℝ) := by
  rw [superRoot_three_eq_superRoot3 hN,
    PiTower.Round8Height2SuperRootTranscendence.height3_irrational_iff hN]
  constructor
  · rintro hno ⟨k, hk2, htet⟩
    rw [PiTower.MoonshotSuperRootDichotomyAndBounds.tetration_nat_three] at htet
    exact hno ⟨k, hk2, by exact_mod_cast htet⟩
  · rintro hno ⟨k, hk2, hkkk⟩
    apply hno ⟨k, hk2, ?_⟩
    rw [PiTower.MoonshotSuperRootDichotomyAndBounds.tetration_nat_three, hkkk]

/-- Specialization: `superRoot 3 2` is unconditionally irrational. -/
theorem irrational_superRoot_three_two : Irrational (superRoot 3 2) := by
  rw [superRoot_three_eq_superRoot3 (by decide)]
  simpa using PiTower.MoonshotSuperRootDichotomyAndBounds.irrational_superRoot3_two

/-- **O3 Control 1 (`h = 1`):** `superRoot 1 N = N` for every `N ≥ 2` (and is rational). -/
theorem o3_superRoot_one_eq_self (N : ℕ) (hN : 2 ≤ N) :
    superRoot 1 N = (N : ℝ) ∧ ¬ Irrational (superRoot 1 N) := by
  have hs := superRoot_one hN
  refine ⟨hs, ?_⟩
  rw [hs]
  intro hirr
  exact hirr ⟨(N : ℚ), by simp⟩

/-- **O3 Control 2 (`h = 2, N = 4`):** `superRoot 2 4 = 2` (rational witness). -/
theorem o3_superRoot_two_four_eq_two :
    superRoot 2 4 = 2 ∧ ¬ Irrational (superRoot 2 4) := by
  rw [superRoot_two_eq_superRoot2 (by decide)]
  exact ⟨PiTower.Round8Height2SuperRootTranscendence.o3_superRoot2_four_eq_two.1,
    PiTower.Round8Height2SuperRootTranscendence.o3_superRoot2_four_eq_two.2.2.1⟩

/-- **O3 Control 3 (`h = 3, N = 16`):** `superRoot 3 16 = 2` (`2 ^ (2 ^ 2) = 16`, rational witness
for sharpness of `irrational_superRoot_three_iff`). -/
theorem o3_superRoot_three_sixteen_eq_two :
    superRoot 3 16 = 2 ∧ ¬ Irrational (superRoot 3 16) := by
  rw [superRoot_three_eq_superRoot3 (by decide)]
  exact ⟨PiTower.MoonshotSuperRootDichotomyAndBounds.o3_superRoot3_sixteen_eq_two.1,
    PiTower.MoonshotSuperRootDichotomyAndBounds.o3_superRoot3_sixteen_eq_two.2.1⟩

/-- **O3 Control 4 (`h = 4, N = 65536`):** `superRoot 4 65536 = 2` (`^4 2 = 65536`, rational witness). -/
theorem o3_superRoot_four_65536_eq_two :
    superRoot 4 65536 = 2 ∧ ¬ Irrational (superRoot 4 65536) := by
  rw [superRoot_four_eq_superRoot4 (by decide)]
  have h4 := PiTower.MoonshotSuperRootDichotomyAndBounds.o3_superRoot4_65536_eq_two.1
  have hcast : ((65536 : ℕ) : ℝ) = (65536 : ℝ) := by norm_num
  rw [hcast, h4]
  refine ⟨rfl, ?_⟩
  intro hirr
  exact hirr ⟨2, by norm_num⟩

end PiTower.Round8AllHeightSuperRootConvergence
