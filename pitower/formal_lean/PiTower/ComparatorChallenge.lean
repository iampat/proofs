import PiTower.Verified.Defs
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.FrozenRound3

/-!
# Lake Comparator Challenge Module (`PiTower.ComparatorChallenge`)

Lives deliberately OUTSIDE `PiTower/Verified/` (owned by Coordinator under Two Keys) so
`lake comparator` in Linux CI can independently replay kernel proof terms of `PiTower` against
challenge theorem statements inside a `bwrap` sandbox while restricting axioms to
`[propext, Quot.sound, Classical.choice]`.

As Round 3 targets in `FrozenRound3Check.lean` move to `status == "proved"`, their
`frozen_<id>` theorem declarations are appended here and in `formal_lean/comparator.json`
(enforced automatically by Gate 6 `verify_round_integrity.py`).
-/

namespace PiTower

theorem tet2_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 2 = (N : ℝ) := sorry

theorem tet3_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 3 = (N : ℝ) := sorry

theorem gelfond_schneider_real : GelfondSchneiderProp := sorry

end PiTower
