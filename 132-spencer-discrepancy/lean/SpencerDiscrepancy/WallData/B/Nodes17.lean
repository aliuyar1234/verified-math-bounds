import SpencerDiscrepancy.WallData.B.Lift
import SpencerDiscrepancy.Wall
import SpencerDiscrepancy.DualAtoms

/-! Rational dual bounds at heat-grid endpoints. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells


private theorem left136 : conjugate Profile.B validB (581/28800) ≤ (5990353064716659856769978211251718370314577261358660409/31398666787976304352653304450312927854592000000000000) := by
  rw [conjugate_tail validB (v := (581/28800)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right136 : conjugate Profile.B validB (152059/28800) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/1114650546165089417666549302373616281098972366233470628376849822829280010200383266814277542441942621693743367667929808803836685027549171266741748539150001191657) := by
  apply (conjugate_log_upper validB (v := (152059/28800)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node136 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (75739/32000) ≤ (291843605784705535569805533537498539577101809061456753597588700063171734113821353074821948095625790906100753982608203731678659770076568755907136517103604238516815548855756180576009265043/1376737711101222808030542168686593694735334064838566467959299513480751325847639553051988140438012931704718480359847236988372551601984964280901241503213509295138969732479385600000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(75739/32000))/(9/10) = (581/28800) by norm_num,
    show ((477/200 : ℝ)+(75739/32000))/(9/10) = (152059/28800) by norm_num]
  linarith only [left136,right136]

private theorem left137 : conjugate Profile.B validB (17/900) ≤ (5993261240579186554310199315798575168118456070958660409/29399095925402942457561785922496097681408000000000000) := by
  rw [conjugate_tail validB (v := (17/900)) (by norm_num) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])]
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop]

private theorem right137 : conjugate Profile.B validB (4753/900) ≤ (132847275934847714326069278585702416055854432256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/1118471439993303195610127901154446213646208010099799142521314421111752198380268328307966439441267435944024323959696794614697197799485876431023361725702351191657) := by
  apply (conjugate_log_upper validB (v := (4753/900)) (by norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop])).trans
  norm_num [Profile.B, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, Cells.B.params, Cells.B.Block000.start, Cells.B.Block048.stop,Moments.expPoly,Finset.sum_range_succ,Nat.factorial]

theorem node137 : wallDual (conjugate Profile.B validB) (477/200) (9/10) (296/125) ≤ (41855166951507010549681072366766817884047596145754076027990096769998194555447176348244062597164197326562502597435663569038456949407892053678543986771425285294170895678952905681122752149/184783037425578276390453201026947123948052596408810249679912942226575116842953793824850205321809737510989069084492409250343712655004324394393962440202362805395100218635059200000000000) := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-(296/125))/(9/10) = (17/900) by norm_num,
    show ((477/200 : ℝ)+(296/125))/(9/10) = (4753/900) by norm_num]
  linarith only [left137,right137]

end SpencerDiscrepancy.WallData.B
