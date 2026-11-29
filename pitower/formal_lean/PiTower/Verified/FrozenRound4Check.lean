import PiTower.Verified.FrozenRound4
import PiTower.Verified.AbstractExpImplications
import PiTower.Verified.RationalTowerBarrier
import PiTower.Verified.OrderedExpBarrier
import PiTower.Verified.RamanujanDifferentialRing
import PiTower.Verified.HolonomyDimensionBound

/-!
# PiTower Round 4: frozen-statement check module (O1)

Binds every proved Round 4 frozen target `T_<id>` in `PiTower.Verified.FrozenRound4`
to its kernel-verified proof term.
-/

namespace PiTower.FrozenRound4

theorem frozen_R4_1a : T_R4_1a := PiTower.AbstractExpImplications.r4_1a

theorem frozen_R4_1b : T_R4_1b := PiTower.RationalTowerBarrier.r4_1b

theorem frozen_R4_1c : T_R4_1c := PiTower.OrderedExpBarrier.r4_1c

theorem frozen_R4_3a : T_R4_3a := PiTower.RamanujanDifferentialRing.r4_3a

theorem frozen_R4_3b : T_R4_3b := PiTower.HolonomyDimensionBound.r4_3b

end PiTower.FrozenRound4
