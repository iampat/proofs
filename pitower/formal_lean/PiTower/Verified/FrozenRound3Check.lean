import PiTower.Verified.FrozenRound3
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.SixExponentials
import PiTower.Verified.RationalTowers
import PiTower.Verified.ExponentialFieldBarrier

/-!
# PiTower Round 3: frozen-statement check module (Oracle O1)

For every target whose status in `pitower/contracts/frozen_round3.json` is `proved`, this module
carries exactly one theorem

  `theorem frozen_<id> : T_<id> := <proof_symbol>`

stated against the frozen definition `PiTower.FrozenRound3.T_<id>` and closed by the proof symbol
recorded for that target in the manifest. Nothing else is declared here: no helper, no instance,
no notation.
-/

namespace PiTower.FrozenRound3

theorem frozen_T1_1a : T_T1_1a := PiTower.GelfondSchneiderCorollaries.t1_1a

theorem frozen_T1_1b : T_T1_1b := PiTower.GelfondSchneiderCorollaries.t1_1b

theorem frozen_T1_1c : T_T1_1c := PiTower.GelfondSchneiderCorollaries.t1_1c

theorem frozen_T1_2 : T_T1_2 := PiTower.GelfondSchneiderCorollaries.t1_2

theorem frozen_T1_3 : T_T1_3 := PiTower.GelfondSchneiderCorollaries.t1_3

theorem frozen_T1_4a : T_T1_4a := PiTower.SixExponentials.t1_4a

theorem frozen_T1_4b : T_T1_4b := PiTower.SixExponentials.t1_4b

theorem frozen_T2_1a_i : T_T2_1a_i := PiTower.RationalTowers.t2_1a_i

theorem frozen_T2_1a_ii : T_T2_1a_ii := PiTower.RationalTowers.t2_1a_ii

theorem frozen_T2_1a_iii : T_T2_1a_iii := PiTower.RationalTowers.t2_1a_iii

theorem frozen_T2_2 : T_T2_2 := PiTower.RationalTowers.t2_2

theorem frozen_T4_2 : T_T4_2 := PiTower.ExponentialFieldBarrier.t4_2

end PiTower.FrozenRound3
