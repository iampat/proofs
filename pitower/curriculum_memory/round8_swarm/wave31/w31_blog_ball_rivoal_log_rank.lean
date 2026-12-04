import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8BallRivoalOddZeta
import PiTower.Verified.Round8BallRivoalSandwichAndWrappers

/-
# Ball-Rivoal: explicit logarithmic rank lower bounds

Staging module for Strike 4A (Wave 31). `Library` mode, bearing `none` on the primary target of
the project.

Starting from the explicit schedule rank bound `ball_rivoal_rank_at_explicit_s` in
`PiTower.Verified.Round8BallRivoalOddZeta`, we deduce quantitative logarithmic lower bounds on the
`ℚ`-dimension of the span of `{1, ζ(3), ζ(5), …, ζ(2s + 1)}`:

* `ball_rivoal_finrank_mono`: monotonicity in `s`.
* `ball_rivoal_log_rank_all`: `(1 / 80) * log s ≤ dim_ℚ span(1, ζ(3), …, ζ(2s + 1))` for all
  `s ≥ 2`.
* `ball_rivoal_log_rank_riemannZeta`: the same bound stated via Mathlib's `(riemannZeta _).re`.
* `ball_rivoal_log_rank_eventually`: improved constant `1 / 32` for all sufficiently large `s`.
* `o3_finrank_span_trivial_upper`: O3 sanity control `dim_ℚ span(1, ζ(3), …, ζ(2s + 1)) ≤ s + 1`.

Note on constants: `1 / 80` and `1 / 32` arise from our PNT-free Chebyshev `U = 220` schedule
(`W = 6969600`, where `log W < 79 / 5 = 15.8`), and are smaller than Ball-Rivoal's PNT-based
constant `1 / (1 + log 2)`.
-/

namespace PiTower.Staging.W31BLogBallRivoalLogRank

open Filter
open PiTower.Round8BallRivoalOddZeta
open PiTower.Round8BallRivoalSandwichAndWrappers

/-- Explicit schedule `s_M = W^(2M) + 2 W^M` with `W = 6969600`. -/
private def brSched (M : ℕ) : ℕ :=
  6969600 ^ M * 6969600 ^ M + 2 * 6969600 ^ M

section

open Classical

private noncomputable def oddZetaFinset (s : ℕ) : Finset ℝ :=
  insert (1 : ℝ) ((Finset.univ : Finset (Fin s)).image fun j => zetaR (2 * j.1 + 3))

private theorem coe_oddZetaFinset (s : ℕ) :
    (oddZetaFinset s : Set ℝ) =
      insert (1 : ℝ) (Set.range fun j : Fin s => zetaR (2 * j.1 + 3)) := by
  simp [oddZetaFinset]

end

private theorem oddZetaSpan_finiteDimensional (s : ℕ) :
    FiniteDimensional ℚ
      (Submodule.span ℚ (insert (1 : ℝ) (Set.range fun j : Fin s => zetaR (2 * j.1 + 3)))) := by
  rw [← coe_oddZetaFinset s]
  exact FiniteDimensional.span_finset ℚ (oddZetaFinset s)

/-- Monotonicity in `s` of the `ℚ`-dimension of the span of
`{1, ζ(3), ζ(5), …, ζ(2s + 1)}`. -/
theorem ball_rivoal_finrank_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    Module.finrank ℚ
        (Submodule.span ℚ (insert (1 : ℝ) (Set.range fun j : Fin s₁ => zetaR (2 * j.1 + 3)))) ≤
      Module.finrank ℚ
        (Submodule.span ℚ (insert (1 : ℝ) (Set.range fun j : Fin s₂ => zetaR (2 * j.1 + 3)))) := by
  have := oddZetaSpan_finiteDimensional s₂
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro x (rfl | ⟨j, rfl⟩)
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨⟨j.1, lt_of_lt_of_le j.2 h⟩, rfl⟩

private theorem one_le_ball_rivoal_finrank (s : ℕ) :
    1 ≤ Module.finrank ℚ
      (Submodule.span ℚ (insert (1 : ℝ) (Set.range fun j : Fin s => zetaR (2 * j.1 + 3)))) := by
  have := oddZetaSpan_finiteDimensional s
  have h1 : Module.finrank ℚ (Submodule.span ℚ {(1 : ℝ)}) = 1 :=
    finrank_span_singleton one_ne_zero
  rw [← h1]
  exact Submodule.finrank_mono
    (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))

private theorem log_W_lt : Real.log (6969600 : ℝ) < 79 / 5 := by
  have he : (19 / 7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog_e : Real.log (19 / 7 : ℝ) < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr he
  have h1 : Real.log (5427 / 100 : ℝ) < 4 * Real.log (19 / 7 : ℝ) := by
    have hp : (5427 / 100 : ℝ) < (19 / 7 : ℝ) ^ 4 := by norm_num
    have hl := Real.log_lt_log (by norm_num) hp
    rw [Real.log_pow] at hl
    push_cast at hl
    exact hl
  have h2 : Real.log (2945 : ℝ) < 2 * Real.log (5427 / 100 : ℝ) := by
    have hp : (2945 : ℝ) < (5427 / 100 : ℝ) ^ 2 := by norm_num
    have hl := Real.log_lt_log (by norm_num) hp
    rw [Real.log_pow] at hl
    push_cast at hl
    exact hl
  have h3 : Real.log (6969600 : ℝ) < Real.log (81 / 100 : ℝ) + 2 * Real.log (2945 : ℝ) := by
    have hp : (6969600 : ℝ) < (81 / 100 : ℝ) * (2945 : ℝ) ^ 2 := by norm_num
    have hl := Real.log_lt_log (by norm_num) hp
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hl
    push_cast at hl
    exact hl
  have h4 : 5 * Real.log (81 / 100 : ℝ) < -Real.log (19 / 7 : ℝ) := by
    have hp : (81 / 100 : ℝ) ^ 5 < (19 / 7 : ℝ)⁻¹ := by norm_num
    have hl := Real.log_lt_log (by norm_num) hp
    rw [Real.log_pow, Real.log_inv] at hl
    push_cast at hl
    exact hl
  linarith

private theorem brSched_le_pow (M : ℕ) : brSched M ≤ 6969600 ^ (2 * M + 1) := by
  have h1 : 1 ≤ 6969600 ^ M := Nat.one_le_pow M 6969600 (by norm_num)
  have h2 : 6969600 ^ M ≤ 6969600 ^ M * 6969600 ^ M := Nat.le_mul_of_pos_right _ h1
  calc brSched M
      = 6969600 ^ M * 6969600 ^ M + 2 * 6969600 ^ M := rfl
    _ ≤ 6969600 ^ M * 6969600 ^ M + 2 * (6969600 ^ M * 6969600 ^ M) := by gcongr
    _ = 3 * 6969600 ^ (2 * M) := by rw [← pow_add, two_mul]; ring
    _ ≤ 6969600 * 6969600 ^ (2 * M) := Nat.mul_le_mul_right _ (by norm_num)
    _ = 6969600 ^ (2 * M + 1) := by rw [pow_succ, mul_comm]

private theorem succ_le_brSched (k : ℕ) : k + 1 ≤ brSched k := by
  have h1 : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have h2 : 2 ^ k ≤ 6969600 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h3 : 6969600 ^ k ≤ 6969600 ^ k * 6969600 ^ k :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
  exact (h1.trans h2).trans (h3.trans (Nat.le_add_right _ _))

private theorem exists_schedule_index {M₀ s : ℕ} (hM₀ : 1 ≤ M₀) (hs : brSched M₀ ≤ s) :
    ∃ M : ℕ, M₀ ≤ M ∧ s < 6969600 ^ (2 * M + 3) ∧
      M ≤ Module.finrank ℚ
        (Submodule.span ℚ (insert (1 : ℝ) (Set.range fun j : Fin s => zetaR (2 * j.1 + 3)))) := by
  let M := Nat.findGreatest (fun k => brSched k ≤ s) s
  have hM₀s : M₀ ≤ s := le_trans (Nat.le_of_succ_le (succ_le_brSched M₀)) hs
  have hM₀M : M₀ ≤ M := Nat.le_findGreatest hM₀s hs
  have hMs_sched : brSched M ≤ s :=
    Nat.findGreatest_spec (P := fun k => brSched k ≤ s) hM₀s hs
  have hMsucc_s : M + 1 ≤ s := le_trans (succ_le_brSched M) hMs_sched
  have hnot : ¬ brSched (M + 1) ≤ s :=
    Nat.findGreatest_is_greatest (P := fun k => brSched k ≤ s) (Nat.lt_succ_self M) hMsucc_s
  have hpow : brSched (M + 1) ≤ 6969600 ^ (2 * M + 3) := by
    simpa only [show 2 * (M + 1) + 1 = 2 * M + 3 by ring] using brSched_le_pow (M + 1)
  have hs_lt : s < 6969600 ^ (2 * M + 3) := lt_of_lt_of_le (Nat.lt_of_not_le hnot) hpow
  obtain ⟨s0, hs0, hrank⟩ := ball_rivoal_rank_at_explicit_s M (hM₀.trans hM₀M)
  have hs0s : s0 ≤ s := by rw [hs0]; exact hMs_sched
  exact ⟨M, hM₀M, hs_lt, hrank.trans (ball_rivoal_finrank_mono hs0s)⟩

private theorem log_le_of_lt_W_pow {s e : ℕ} (hs : 0 < s) (hse : s < 6969600 ^ e) :
    Real.log (s : ℝ) ≤ (e : ℝ) * (79 / 5) := by
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hs_le : (s : ℝ) ≤ (6969600 : ℝ) ^ e := by exact_mod_cast hse.le
  have hlog : Real.log (s : ℝ) ≤ (e : ℝ) * Real.log (6969600 : ℝ) := by
    calc Real.log (s : ℝ)
        ≤ Real.log ((6969600 : ℝ) ^ e) := Real.log_le_log hs0 hs_le
      _ = (e : ℝ) * Real.log (6969600 : ℝ) := Real.log_pow _ _
  exact hlog.trans (mul_le_mul_of_nonneg_left log_W_lt.le (Nat.cast_nonneg e))

/-- Explicit logarithmic lower bound for every `s ≥ 2` on the `ℚ`-dimension of the span of
`{1, ζ(3), ζ(5), …, ζ(2s + 1)}`. Note that the explicit constant `1 / 80` comes from our
PNT-free Chebyshev `U = 220` schedule (`W = 6969600`) and is smaller than Ball-Rivoal's
PNT-based constant `1 / (1 + log 2)`. -/
theorem ball_rivoal_log_rank_all (s : ℕ) (hs : 2 ≤ s) :
    (1 / 80 : ℝ) * Real.log (s : ℝ) ≤
      (Module.finrank ℚ (Submodule.span ℚ
        (insert (1 : ℝ) (Set.range fun j : Fin s => zetaR (2 * j.1 + 3)))) : ℝ) := by
  have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) hs
  by_cases hs1 : brSched 1 ≤ s
  · obtain ⟨M, hM1, hs_lt, hrank⟩ := exists_schedule_index le_rfl hs1
    have hlog := log_le_of_lt_W_pow hs_pos hs_lt
    push_cast at hlog
    have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hrankr : (M : ℝ) ≤ (Module.finrank ℚ (Submodule.span ℚ
        (insert (1 : ℝ) (Set.range fun j : Fin s => zetaR (2 * j.1 + 3)))) : ℝ) := by
      exact_mod_cast hrank
    linarith
  · have hlt : s < 6969600 ^ 3 := lt_of_lt_of_le (Nat.lt_of_not_le hs1) (brSched_le_pow 1)
    have hlog := log_le_of_lt_W_pow hs_pos hlt
    push_cast at hlog
    have hrank1 : (1 : ℝ) ≤ (Module.finrank ℚ (Submodule.span ℚ
        (insert (1 : ℝ) (Set.range fun j : Fin s => zetaR (2 * j.1 + 3)))) : ℝ) := by
      exact_mod_cast one_le_ball_rivoal_finrank s
    linarith

/-- Explicit logarithmic lower bound for every `s ≥ 2` in terms of Mathlib's `riemannZeta`.
As in `ball_rivoal_log_rank_all`, the explicit constant `1 / 80` comes from our PNT-free
Chebyshev `U = 220` schedule and is smaller than Ball-Rivoal's PNT-based `1 / (1 + log 2)`
constant. -/
theorem ball_rivoal_log_rank_riemannZeta (s : ℕ) (hs : 2 ≤ s) :
    (1 / 80 : ℝ) * Real.log (s : ℝ) ≤
      (Module.finrank ℚ (Submodule.span ℚ
        (insert (1 : ℝ) ((fun j : Fin s => (riemannZeta (2 * j.1 + 3)).re) '' Set.univ))) : ℝ) := by
  have hfun : (fun j : Fin s => (riemannZeta (2 * j.1 + 3)).re) =
      fun j : Fin s => zetaR (2 * j.1 + 3) := by
    funext j
    have h2 := riemannZeta_natCast_eq_zetaR (i := 2 * j.1 + 3) (by omega)
    have h3 : ((2 * j.1 + 3 : ℕ) : ℂ) = 2 * (j.1 : ℂ) + 3 := by push_cast; ring
    rw [← h3, h2, Complex.ofReal_re]
  rw [hfun, Set.image_univ]
  exact ball_rivoal_log_rank_all s hs

/-- Asymptotic explicit logarithmic lower bound with improved constant `1 / 32` for all
sufficiently large `s`. As above, this constant comes from our PNT-free Chebyshev `U = 220`
schedule (`2 * log 6969600 < 31.6 < 32`) and is smaller than Ball-Rivoal's PNT-based
`1 / (1 + log 2)` constant. -/
theorem ball_rivoal_log_rank_eventually :
    ∀ᶠ s : ℕ in Filter.atTop,
      (1 / 32 : ℝ) * Real.log (s : ℝ) ≤
        (Module.finrank ℚ (Submodule.span ℚ
          (insert (1 : ℝ) (Set.range fun j : Fin s => zetaR (2 * j.1 + 3)))) : ℝ) := by
  refine Filter.eventually_atTop.mpr ⟨brSched 120, fun s hs => ?_⟩
  have hs_pos : 0 < s :=
    lt_of_lt_of_le (Nat.lt_of_lt_of_le (by norm_num) (succ_le_brSched 120)) hs
  obtain ⟨M, hM120, hs_lt, hrank⟩ := exists_schedule_index (M₀ := 120) (by norm_num) hs
  have hlog := log_le_of_lt_W_pow hs_pos hs_lt
  push_cast at hlog
  have hM120r : (120 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM120
  have hrankr : (M : ℝ) ≤ (Module.finrank ℚ (Submodule.span ℚ
      (insert (1 : ℝ) (Set.range fun j : Fin s => zetaR (2 * j.1 + 3)))) : ℝ) := by
    exact_mod_cast hrank
  linarith

/-- O3 sanity control: the `ℚ`-span of `{1, ζ(3), ζ(5), …, ζ(2s + 1)}` is finite-dimensional
of dimension at most `s + 1`, confirming that `Module.finrank` is bounded by the generator
count and cannot be vacuously inflated or degenerate to `0` from infinite dimensionality. -/
theorem o3_finrank_span_trivial_upper (s : ℕ) :
    Module.finrank ℚ
        (Submodule.span ℚ (insert (1 : ℝ) (Set.range fun j : Fin s => zetaR (2 * j.1 + 3)))) ≤
      s + 1 := by
  classical
  rw [← coe_oddZetaFinset s]
  refine (finrank_span_finset_le_card (oddZetaFinset s)).trans ?_
  unfold oddZetaFinset
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans (by simp)))

end PiTower.Staging.W31BLogBallRivoalLogRank
