import PiTower.Verified.FrozenRound5
import PiTower.Verified.CoupledComplexTowerRank4
import PiTower.Verified.HadamardDeterminantBound
import PiTower.Verified.HansonConstantFreeLcm
import PiTower.Verified.WeakPntSzzbAndPrimeWindow
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.CoupledPiTowerTrdegTwo
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.CdtKoebeRankTwoPi
import PiTower.Verified.GeometricGridGelfondQuartic
import PiTower.Verified.SzzbAndHansonPntFreeSharp
import PiTower.Verified.ZudilinZzTwoTwoThreeMeasure

/-!
# PiTower Round 5: Frozen-Statement Check Module (O1)

Binds every proved Round 5 frozen target `T_<id>` in `PiTower.Verified.FrozenRound5`
to its kernel-verified proof term.
-/

namespace PiTower.FrozenRound5

theorem frozen_R5_1b : T_R5_1b :=
  PiTower.CoupledComplexTowerRank4.coupled_pi_tower_logs_finrank_ge_four

theorem frozen_R5_3a : T_R5_3a :=
  ⟨fun m A => PiTower.HadamardDeterminantBound.hadamard_det_norm_sq_le_prod_row_sum_sq A,
   PiTower.HansonConstantFreeLcm.lcmUpto_le_three_pow⟩

theorem frozen_R5_szzb_86 : T_R5_szzb_86 :=
  PiTower.WeakPntSzzbAndPrimeWindow.szzb_weakPnt_not_liouvilleWith_86_div_10_pi

theorem frozen_R5_pi_trdeg2_six : T_R5_pi_trdeg2_six :=
  PiTower.PiTowerTrdegTwo.pi_tower_exists_algebraicIndependent

theorem frozen_R5_coupled_trdeg2 : T_R5_coupled_trdeg2 :=
  PiTower.CoupledPiTowerTrdegTwo.coupled_pi_tower_exists_algebraicIndependent

theorem frozen_R5_euler_gs_family : T_R5_euler_gs_family :=
  fun _ hβ hβI => PiTower.BarrierSchanuelDefectAndEulerGs.transcendental_exp_pi_mul hβ hβI

theorem frozen_R5_koebe_mu : T_R5_koebe_mu :=
  ⟨PiTower.CdtKoebeRankTwoPi.cdt_koebe_muHol_lt_564_div_25_hanson_298,
   PiTower.CdtKoebeRankTwoPi.cdt_koebe_muHol_in_15084_to_15086.1,
   PiTower.CdtKoebeRankTwoPi.cdt_koebe_muHol_in_15084_to_15086.2⟩

theorem frozen_R5_pi_trdeg2_five : T_R5_pi_trdeg2_five :=
  PiTower.GeometricGridGelfondQuartic.pi_tower_exists_algebraicIndependent_five

theorem frozen_R5_euler_geometric_trdeg2 : T_R5_euler_geometric_trdeg2 :=
  PiTower.GeometricGridGelfondQuartic.euler_geometric_exists_algebraicIndependent

theorem frozen_R5_gelfond_quartic : T_R5_gelfond_quartic :=
  PiTower.GeometricGridGelfondQuartic.gelfond_quartic_two_pow_exists_algebraicIndependent

theorem frozen_R5_pnt_free_pi_lt_107_div_10 : T_R5_pnt_free_pi_lt_107_div_10 :=
  PiTower.SzzbAndHansonPntFreeSharp.szzb_pntFree_not_liouvilleWith_107_div_10_pi

theorem frozen_R5_pi_mu_lt_8 : T_R5_pi_mu_lt_8 :=
  PiTower.ZudilinZzTwoTwoThreeMeasure.zz_not_liouvilleWith_8_pi

theorem frozen_R5_pi_mu_lt_711_div_100 : T_R5_pi_mu_lt_711_div_100 :=
  PiTower.ZudilinZzTwoTwoThreeMeasure.zz_not_liouvilleWith_711_div_100_pi

end PiTower.FrozenRound5
