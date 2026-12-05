import MartonPFR.PointPack
import MartonPFR.R5Results.Branch4
import MartonPFR.R5Results.Branch5
import MartonPFR.R5Results.Branch6
import MartonPFR.R5Results.Branch7
import MartonPFR.R5Results.Branch8
import MartonPFR.R5Results.Branch9
import MartonPFR.R5Results.Branch10
import MartonPFR.R5Results.Branch11
import MartonPFR.R5Results.Branch12
import MartonPFR.R5Results.Branch13
import MartonPFR.R5Results.Branch14
import MartonPFR.R5Results.Branch15
import MartonPFR.R5Results.Branch16
import MartonPFR.R5Results.Branch17
import MartonPFR.R5Results.Branch18
import MartonPFR.R5Results.Branch19
import MartonPFR.R5Results.Branch20
import MartonPFR.R5Results.Branch21
import MartonPFR.R5Results.Branch22
import MartonPFR.R5Results.Branch23
import MartonPFR.R5Results.Branch24
import MartonPFR.R5Results.Branch25
import MartonPFR.R5Results.Branch26
import MartonPFR.R5Results.Branch27
import MartonPFR.R5Results.Branch28
import MartonPFR.R5Results.Branch29
import MartonPFR.R5Results.Branch30
import MartonPFR.R5Results.Branch31
import MartonPFR.R5Results.Branch32
import MartonPFR.R5Results.Branch33
import MartonPFR.R5Results.Branch34
import MartonPFR.R5Results.Branch35
import MartonPFR.R5Results.Branch36
import MartonPFR.R5Results.Branch37
import MartonPFR.R5Results.Branch38
import MartonPFR.R5Results.Branch39
import MartonPFR.R5Results.Branch40
import MartonPFR.R5Results.Branch41
import MartonPFR.R5Results.Branch42
import MartonPFR.R5Results.Branch43
import MartonPFR.R5Results.Branch44
import MartonPFR.R5Results.Branch45
import MartonPFR.R5Results.Branch46
import MartonPFR.R5Results.Klbranch4
import MartonPFR.R5Results.Klbranch5
import MartonPFR.R5Results.Klbranch6
import MartonPFR.R5Results.Klbranch7
import MartonPFR.R5Results.Klbranch8
import MartonPFR.R5Results.Klbranch9
import MartonPFR.R5Results.Klbranch10
import MartonPFR.R5Results.Klbranch11
import MartonPFR.R5Results.Klbranch12
import MartonPFR.R5Results.Klbranch13
import MartonPFR.R5Results.Klbranch14
import MartonPFR.R5Results.Klbranch15
import MartonPFR.R5Results.Klbranch16
import MartonPFR.R5Results.Klbranch17
import MartonPFR.R5Results.Klbranch18
import MartonPFR.R5Results.Klbranch19
import MartonPFR.R5Results.Klbranch20
import MartonPFR.R5Results.Klbranch21
import MartonPFR.R5Results.Klbranch22
import MartonPFR.R5Results.Klbranch23
import MartonPFR.R5Results.Klbranch24
import MartonPFR.R5Results.Klbranch25
import MartonPFR.R5Results.Klbranch26
import MartonPFR.R5Results.Klbranch27
import MartonPFR.R5Results.Klbranch28
import MartonPFR.R5Results.Klbranch29
import MartonPFR.R5Results.Klbranch30
import MartonPFR.R5Results.Klbranch31
import MartonPFR.R5Results.Klbranch32
import MartonPFR.R5Results.Klbranch33
import MartonPFR.R5Results.Klbranch34
import MartonPFR.R5Results.Klbranch35
import MartonPFR.R5Results.Klbranch36
import MartonPFR.R5Results.Klbranch37
import MartonPFR.R5Results.Klbranch38
import MartonPFR.R5Results.Klbranch39
import MartonPFR.R5Results.Klbranch40
import MartonPFR.R5Results.Klbranch41
import MartonPFR.R5Results.Klbranch42
import MartonPFR.R5Results.Klbranch43
import MartonPFR.R5Results.Klbranch44
import MartonPFR.R5Results.Klbranch45
import MartonPFR.R5Results.Klbranch46
import MartonPFR.R5Results.Klbranch48
import MartonPFR.R5Results.Klbranch49
import MartonPFR.R5Results.Klbranch50
import MartonPFR.R5Results.Klbranch51
import MartonPFR.R5Results.Klbranch52
import MartonPFR.R5Results.Klbranch53
import MartonPFR.R5Results.Klbranch54
import MartonPFR.R5Results.Klbranch55
import MartonPFR.R5Results.Klbranch57
import MartonPFR.R5Results.Klbranch58
import MartonPFR.R5Results.Klbranch60
import MartonPFR.R5Results.Klbranch61
import MartonPFR.R5Results.Klbranch62
import MartonPFR.R5Results.Klbranch63

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5KL

private abbrev commonClaim := PointClaim curves.common commonTargets.diagonal.value commonTargets.general.value contraction.value
private def commonPack : Array {p : KLCurvePoint // commonClaim p} := #[
  ⟨⟨1102069, 35542566, 1000000⟩, @Branch4.R5.bounded⟩,
  ⟨⟨562556, 14316059, 500000⟩, @Branch5.R5.bounded⟩,
  ⟨⟨1179373, 19620129, 1000000⟩, @Branch6.R5.bounded⟩,
  ⟨⟨1220701, 16083769, 1000000⟩, @Branch7.R5.bounded⟩,
  ⟨⟨1266234, 13576563, 1000000⟩, @Branch8.R5.bounded⟩,
  ⟨⟨678726, 5200855, 500000⟩, @Branch9.R5.bounded⟩,
  ⟨⟨714973, 4468908, 500000⟩, @Branch10.R5.bounded⟩,
  ⟨⟨1532005, 7561533, 1000000⟩, @Branch11.R5.bounded⟩,
  ⟨⟨801705, 3448166, 500000⟩, @Branch12.R5.bounded⟩,
  ⟨⟨833807, 3214709, 500000⟩, @Branch13.R5.bounded⟩,
  ⟨⟨175542, 592529, 100000⟩, @Branch14.R5.bounded⟩,
  ⟨⟨1848759, 5498937, 1000000⟩, @Branch15.R5.bounded⟩,
  ⟨⟨1893599, 5328707, 1000000⟩, @Branch16.R5.bounded⟩,
  ⟨⟨2024329, 4910283, 1000000⟩, @Branch17.R5.bounded⟩,
  ⟨⟨515757, 1200675, 250000⟩, @Branch18.R5.bounded⟩,
  ⟨⟨2115605, 4673156, 1000000⟩, @Branch19.R5.bounded⟩,
  ⟨⟨2164509, 4570004, 1000000⟩, @Branch20.R5.bounded⟩,
  ⟨⟨2224318, 4456927, 1000000⟩, @Branch21.R5.bounded⟩,
  ⟨⟨2244251, 4422703, 1000000⟩, @Branch22.R5.bounded⟩,
  ⟨⟨1210793, 2078969, 500000⟩, @Branch23.R5.bounded⟩,
  ⟨⟨2503707, 4051581, 1000000⟩, @Branch24.R5.bounded⟩,
  ⟨⟨2549371, 4001111, 1000000⟩, @Branch25.R5.bounded⟩,
  ⟨⟨2702744, 3846393, 1000000⟩, @Branch26.R5.bounded⟩,
  ⟨⟨1373931, 1903403, 500000⟩, @Branch27.R5.bounded⟩,
  ⟨⟨690955, 948329, 250000⟩, @Branch28.R5.bounded⟩,
  ⟨⟨3308040, 3410917, 1000000⟩, @Branch29.R5.bounded⟩,
  ⟨⟨1665680, 1697557, 500000⟩, @Branch30.R5.bounded⟩,
  ⟨⟨1752053, 1639958, 500000⟩, @Branch31.R5.bounded⟩,
  ⟨⟨3585189, 3236217, 1000000⟩, @Branch32.R5.bounded⟩,
  ⟨⟨3634483, 3214538, 1000000⟩, @Branch33.R5.bounded⟩,
  ⟨⟨3721130, 3183021, 1000000⟩, @Branch34.R5.bounded⟩,
  ⟨⟨478415, 393946, 125000⟩, @Branch35.R5.bounded⟩,
  ⟨⟨3898777, 3134346, 1000000⟩, @Branch36.R5.bounded⟩,
  ⟨⟨4426863, 3034858, 1000000⟩, @Branch37.R5.bounded⟩,
  ⟨⟨4501885, 3021051, 1000000⟩, @Branch38.R5.bounded⟩,
  ⟨⟨4910754, 2969751, 1000000⟩, @Branch39.R5.bounded⟩,
  ⟨⟨5205061, 2943665, 1000000⟩, @Branch40.R5.bounded⟩,
  ⟨⟨5600557, 2922895, 1000000⟩, @Branch41.R5.bounded⟩,
  ⟨⟨5614788, 2922357, 1000000⟩, @Branch42.R5.bounded⟩,
  ⟨⟨4676489, 2991628, 1000000⟩, @Branch43.R5.bounded⟩,
  ⟨⟨5696527, 2919905, 1000000⟩, @Branch44.R5.bounded⟩,
  ⟨⟨1258817, 13917463, 1000000⟩, @Branch45.R5.bounded⟩,
  ⟨⟨2288467, 4351403, 1000000⟩, @Branch46.R5.bounded⟩,
]

theorem commonSymmetric : SymmetricRows curves.common commonTargets.diagonal.value commonTargets.general.value contraction.value :=
  packed_curves curves.common commonTargets.diagonal.value commonTargets.general.value contraction.value commonPack
    (Array.ext' (by rw [Array.toList_map]; rfl))

private abbrev specialClaim := PointClaim curves.special curves.base.value commonTargets.general.value contraction.value
private def specialPack : Array {p : KLCurvePoint // specialClaim p} := #[
  ⟨⟨1100625, 35495969, 1000000⟩, @Klbranch4.R5.bounded⟩,
  ⟨⟨1123456, 28589945, 1000000⟩, @Klbranch5.R5.bounded⟩,
  ⟨⟨1177263, 19585008, 1000000⟩, @Klbranch6.R5.bounded⟩,
  ⟨⟨609132, 8025829, 500000⟩, @Klbranch7.R5.bounded⟩,
  ⟨⟨1263452, 13546725, 1000000⟩, @Klbranch8.R5.bounded⟩,
  ⟨⟨1354041, 10375570, 1000000⟩, @Klbranch9.R5.bounded⟩,
  ⟨⟨1426026, 8913313, 1000000⟩, @Klbranch10.R5.bounded⟩,
  ⟨⟨763693, 3769367, 500000⟩, @Klbranch11.R5.bounded⟩,
  ⟨⟨1598303, 6874367, 1000000⟩, @Klbranch12.R5.bounded⟩,
  ⟨⟨1662099, 6408155, 1000000⟩, @Klbranch13.R5.bounded⟩,
  ⟨⟨1749333, 5904744, 1000000⟩, @Klbranch14.R5.bounded⟩,
  ⟨⟨1842070, 5479041, 1000000⟩, @Klbranch15.R5.bounded⟩,
  ⟨⟨235828, 663635, 125000⟩, @Klbranch16.R5.bounded⟩,
  ⟨⟨2016467, 4891212, 1000000⟩, @Klbranch17.R5.bounded⟩,
  ⟨⟨2054933, 4783853, 1000000⟩, @Klbranch18.R5.bounded⟩,
  ⟨⟨526801, 1163650, 250000⟩, @Klbranch19.R5.bounded⟩,
  ⟨⟨2155820, 4551657, 1000000⟩, @Klbranch20.R5.bounded⟩,
  ⟨⟨2215266, 4438789, 1000000⟩, @Klbranch21.R5.bounded⟩,
  ⟨⟨2235083, 4404635, 1000000⟩, @Klbranch22.R5.bounded⟩,
  ⟨⟨2411317, 4140303, 1000000⟩, @Klbranch23.R5.bounded⟩,
  ⟨⟨2492963, 4034195, 1000000⟩, @Klbranch24.R5.bounded⟩,
  ⟨⟨507670, 796763, 200000⟩, @Klbranch25.R5.bounded⟩,
  ⟨⟨2690809, 3829408, 1000000⟩, @Klbranch26.R5.bounded⟩,
  ⟨⟨2735650, 3789887, 1000000⟩, @Klbranch27.R5.bounded⟩,
  ⟨⟨2751523, 3776438, 1000000⟩, @Klbranch28.R5.bounded⟩,
  ⟨⟨823075, 848672, 250000⟩, @Klbranch29.R5.bounded⟩,
  ⟨⟨3315461, 3378909, 1000000⟩, @Klbranch30.R5.bounded⟩,
  ⟨⟨3487006, 3263909, 1000000⟩, @Klbranch31.R5.bounded⟩,
  ⟨⟨1783845, 1610211, 500000⟩, @Klbranch32.R5.bounded⟩,
  ⟨⟨3616720, 3198827, 1000000⟩, @Klbranch33.R5.bounded⟩,
  ⟨⟨3702877, 3167408, 1000000⟩, @Klbranch34.R5.bounded⟩,
  ⟨⟨3808483, 3136057, 1000000⟩, @Klbranch35.R5.bounded⟩,
  ⟨⟨3879579, 3118912, 1000000⟩, @Klbranch36.R5.bounded⟩,
  ⟨⟨4404684, 3019653, 1000000⟩, @Klbranch37.R5.bounded⟩,
  ⟨⟨4479256, 3005867, 1000000⟩, @Klbranch38.R5.bounded⟩,
  ⟨⟨4886044, 2954809, 1000000⟩, @Klbranch39.R5.bounded⟩,
  ⟨⟨5178703, 2928760, 1000000⟩, @Klbranch40.R5.bounded⟩,
  ⟨⟨5572272, 2908133, 1000000⟩, @Klbranch41.R5.bounded⟩,
  ⟨⟨5586435, 2907601, 1000000⟩, @Klbranch42.R5.bounded⟩,
  ⟨⟨4653033, 2976623, 1000000⟩, @Klbranch43.R5.bounded⟩,
  ⟨⟨5667791, 2905176, 1000000⟩, @Klbranch44.R5.bounded⟩,
  ⟨⟨1256096, 13887385, 1000000⟩, @Klbranch45.R5.bounded⟩,
  ⟨⟨1139521, 2166740, 500000⟩, @Klbranch46.R5.bounded⟩,
  ⟨⟨1341352, 10706833, 1000000⟩, @Klbranch48.R5.bounded⟩,
  ⟨⟨1481304, 8113667, 1000000⟩, @Klbranch49.R5.bounded⟩,
  ⟨⟨1411566, 9163105, 1000000⟩, @Klbranch50.R5.bounded⟩,
  ⟨⟨1807513, 5624479, 1000000⟩, @Klbranch51.R5.bounded⟩,
  ⟨⟨2875495, 3679687, 1000000⟩, @Klbranch52.R5.bounded⟩,
  ⟨⟨1585132, 6985263, 1000000⟩, @Klbranch53.R5.bounded⟩,
  ⟨⟨1171518, 20236213, 1000000⟩, @Klbranch54.R5.bounded⟩,
  ⟨⟨1121003, 29148052, 1000000⟩, @Klbranch55.R5.bounded⟩,
  ⟨⟨3932517, 3107644, 1000000⟩, @Klbranch57.R5.bounded⟩,
  ⟨⟨4606923, 2983151, 1000000⟩, @Klbranch58.R5.bounded⟩,
  ⟨⟨1416537, 9071750, 1000000⟩, @Klbranch60.R5.bounded⟩,
  ⟨⟨3601903, 3204688, 1000000⟩, @Klbranch61.R5.bounded⟩,
  ⟨⟨3585447, 3211815, 1000000⟩, @Klbranch62.R5.bounded⟩,
  ⟨⟨935598, 594739, 200000⟩, @Klbranch63.R5.bounded⟩,
]

theorem specialSymmetric : SymmetricRows curves.special curves.base.value commonTargets.general.value contraction.value :=
  packed_curves curves.special curves.base.value commonTargets.general.value contraction.value specialPack
    (Array.ext' (by rw [Array.toList_map]; rfl))


end MartonPFR.Certificate.R5Common
