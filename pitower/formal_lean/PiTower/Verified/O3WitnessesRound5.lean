import PiTower.Verified.FrozenRound5
import PiTower.Verified.CoupledComplexTowerRank4
import PiTower.Verified.ChebyshevLcmBound
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.CdtKoebeRankTwoPi

/-!
# Round 5 O3 Hypothesis-Necessity Witnesses (`PiTower.Verified.O3WitnessesRound5`)

Proves all four Round 5 O3 hypothesis-necessity witness specifications from
`PiTower.FrozenRound5`:
- `o3_W_R5_1b_nonint_needed`
- `o3_W_R5_3a_two_pow_fails`
- `o3_W_R5_euler_gs_imag_rat_needed`
- `o3_W_R5_koebe_neg_one_slope_neg`
-/

namespace PiTower.O3WitnessesRound5

theorem o3_W_R5_1b_nonint_needed : PiTower.FrozenRound5.W_R5_1b_nonint_needed :=
  PiTower.CoupledComplexTowerRank4.o3_nonint_needed_for_rank4

theorem o3_W_R5_3a_two_pow_fails : PiTower.FrozenRound5.W_R5_3a_two_pow_fails :=
  PiTower.ChebyshevLcmBound.O3_lcmUpto_not_le_two_pow

theorem o3_W_R5_euler_gs_imag_rat_needed : PiTower.FrozenRound5.W_R5_euler_gs_imag_rat_needed :=
  PiTower.BarrierSchanuelDefectAndEulerGs.o3_euler_gs_i_div_three

theorem o3_W_R5_koebe_neg_one_slope_neg : PiTower.FrozenRound5.W_R5_koebe_neg_one_slope_neg :=
  PiTower.CdtKoebeRankTwoPi.o3_koebe_a_neg_one_slope_neg

end PiTower.O3WitnessesRound5
