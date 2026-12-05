import SpencerDiscrepancy.WallData.B.Leaves00
import SpencerDiscrepancy.WallData.B.Leaves01
import SpencerDiscrepancy.WallData.B.Leaves02
import SpencerDiscrepancy.WallData.B.Leaves03
import SpencerDiscrepancy.WallData.B.Leaves04
import SpencerDiscrepancy.WallData.B.Leaves05
import SpencerDiscrepancy.WallData.B.Leaves06
import SpencerDiscrepancy.WallData.B.Leaves07
import SpencerDiscrepancy.WallData.B.Leaves08
import SpencerDiscrepancy.WallData.B.Leaves09
import SpencerDiscrepancy.WallData.B.Leaves10
import SpencerDiscrepancy.WallData.B.Leaves11
import SpencerDiscrepancy.WallData.B.Leaves12
import SpencerDiscrepancy.WallData.B.Leaves13
import SpencerDiscrepancy.WallData.B.Leaves14
import SpencerDiscrepancy.WallData.B.Leaves15
import SpencerDiscrepancy.WallData.B.Leaves16
import SpencerDiscrepancy.WallData.B.Leaves17
    
/-! The signed heat majorant on the entire wall interval. -/

namespace SpencerDiscrepancy.WallData.B

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells

theorem majorant {x : ℝ} (hx : |x| ≤ Heat.wall) :
    wallDual (conjugate Profile.B validB) (477/200) (9/10) x ≤ Heat.eval Heat.termsB 0 x := by
  have h : ∀ y ∈ Set.Icc (0 : ℝ) (296/125),
      wallDual (conjugate Profile.B validB) (477/200) (9/10) y ≤ Heat.eval Heat.termsB 0 y :=
    (interval_union (interval_union (interval_union (interval_union (interval_union (interval_union (interval_union leaf0 leaf1) (interval_union leaf2 leaf3)) (interval_union (interval_union leaf4 leaf5) (interval_union leaf6 leaf7))) (interval_union (interval_union (interval_union leaf8 leaf9) (interval_union leaf10 leaf11)) (interval_union (interval_union leaf12 leaf13) (interval_union leaf14 (interval_union leaf15 leaf16))))) (interval_union (interval_union (interval_union (interval_union leaf17 leaf18) (interval_union leaf19 leaf20)) (interval_union (interval_union leaf21 leaf22) (interval_union leaf23 leaf24))) (interval_union (interval_union (interval_union leaf25 leaf26) (interval_union leaf27 leaf28)) (interval_union (interval_union leaf29 leaf30) (interval_union leaf31 (interval_union leaf32 leaf33)))))) (interval_union (interval_union (interval_union (interval_union (interval_union leaf34 leaf35) (interval_union leaf36 leaf37)) (interval_union (interval_union leaf38 leaf39) (interval_union leaf40 leaf41))) (interval_union (interval_union (interval_union leaf42 leaf43) (interval_union leaf44 leaf45)) (interval_union (interval_union leaf46 leaf47) (interval_union leaf48 (interval_union leaf49 leaf50))))) (interval_union (interval_union (interval_union (interval_union leaf51 leaf52) (interval_union leaf53 leaf54)) (interval_union (interval_union leaf55 leaf56) (interval_union leaf57 leaf58))) (interval_union (interval_union (interval_union leaf59 leaf60) (interval_union leaf61 leaf62)) (interval_union (interval_union leaf63 leaf64) (interval_union leaf65 (interval_union leaf66 leaf67))))))) (interval_union (interval_union (interval_union (interval_union (interval_union (interval_union leaf68 leaf69) (interval_union leaf70 leaf71)) (interval_union (interval_union leaf72 leaf73) (interval_union leaf74 leaf75))) (interval_union (interval_union (interval_union leaf76 leaf77) (interval_union leaf78 leaf79)) (interval_union (interval_union leaf80 leaf81) (interval_union leaf82 (interval_union leaf83 leaf84))))) (interval_union (interval_union (interval_union (interval_union leaf85 leaf86) (interval_union leaf87 leaf88)) (interval_union (interval_union leaf89 leaf90) (interval_union leaf91 leaf92))) (interval_union (interval_union (interval_union leaf93 leaf94) (interval_union leaf95 leaf96)) (interval_union (interval_union leaf97 leaf98) (interval_union leaf99 (interval_union leaf100 leaf101)))))) (interval_union (interval_union (interval_union (interval_union (interval_union leaf102 leaf103) (interval_union leaf104 leaf105)) (interval_union (interval_union leaf106 leaf107) (interval_union leaf108 leaf109))) (interval_union (interval_union (interval_union leaf110 leaf111) (interval_union leaf112 leaf113)) (interval_union (interval_union leaf114 leaf115) (interval_union leaf116 (interval_union leaf117 leaf118))))) (interval_union (interval_union (interval_union (interval_union leaf119 leaf120) (interval_union leaf121 leaf122)) (interval_union (interval_union leaf123 leaf124) (interval_union leaf125 (interval_union leaf126 leaf127)))) (interval_union (interval_union (interval_union leaf128 leaf129) (interval_union leaf130 leaf131)) (interval_union (interval_union leaf132 leaf133) (interval_union leaf134 (interval_union leaf135 leaf136))))))))
  rcases le_total 0 x with hp | hn
  · exact h x ⟨hp,by simpa [abs_of_nonneg hp,Heat.wall] using hx⟩
  · have hh := h (-x) ⟨neg_nonneg.mpr hn,by simpa [abs_of_nonpos hn,Heat.wall] using hx⟩
    rw [Heat.symmetricB] at hh
    simpa [wallDual,add_comm,sub_eq_add_neg] using hh

end SpencerDiscrepancy.WallData.B
