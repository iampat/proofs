import PiTower.Verified.FrozenRound3

/-!
# PiTower Round 3: frozen-statement check module (Oracle O1)

For every target whose status in `pitower/contracts/frozen_round3.json` is `proved`, this module
carries exactly one theorem

  `theorem frozen_<id> : T_<id> := <proof_symbol>`

stated against the frozen definition `PiTower.FrozenRound3.T_<id>` and closed by the proof symbol
recorded for that target in the manifest. Nothing else is declared here: no helper, no instance,
no notation. The Oracle (statement owner) is the only writer of this file.

At the Phase 0 freeze no target is proved, so the namespace below is empty.
-/

namespace PiTower.FrozenRound3

end PiTower.FrozenRound3
