import PiTower.Verified.Defs
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.FrozenRound3
import PiTower.Verified.FrozenRound4

/-!
# Lake Comparator Challenge Module (`PiTower.ComparatorChallenge`)

Lives deliberately OUTSIDE `PiTower/Verified/` so `lake comparator` in Linux CI can independently
replay kernel proof terms of `PiTower` against challenge theorem statements inside a `bwrap`
sandbox while restricting axioms to `[propext, Quot.sound, Classical.choice]`.
-/

namespace PiTower

theorem tet2_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 2 = (N : ℝ) := sorry

theorem tet3_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 3 = (N : ℝ) := sorry

theorem gelfond_schneider_real : GelfondSchneiderProp := sorry

end PiTower

namespace PiTower.FrozenRound3

theorem frozen_T1_1a : T_T1_1a := sorry

theorem frozen_T1_1b : T_T1_1b := sorry

theorem frozen_T1_1c : T_T1_1c := sorry

theorem frozen_T1_2 : T_T1_2 := sorry

theorem frozen_T1_3 : T_T1_3 := sorry

theorem frozen_T1_4a : T_T1_4a := sorry

theorem frozen_T1_4b : T_T1_4b := sorry

theorem frozen_T2_1a_i : T_T2_1a_i := sorry

theorem frozen_T2_1a_ii : T_T2_1a_ii := sorry

theorem frozen_T2_1a_iii : T_T2_1a_iii := sorry

theorem frozen_T2_2 : T_T2_2 := sorry

theorem frozen_T4_2 : T_T4_2 := sorry

end PiTower.FrozenRound3

namespace PiTower.FrozenRound4

theorem frozen_R4_1a : T_R4_1a := sorry

theorem frozen_R4_1b : T_R4_1b := sorry

theorem frozen_R4_1c : T_R4_1c := sorry

theorem frozen_R4_3a : T_R4_3a := sorry

theorem frozen_R4_3b : T_R4_3b := sorry

end PiTower.FrozenRound4
