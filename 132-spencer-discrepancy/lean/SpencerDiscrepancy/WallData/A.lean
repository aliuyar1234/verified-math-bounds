import SpencerDiscrepancy.WallData.A.Leaves00
import SpencerDiscrepancy.WallData.A.Leaves01
import SpencerDiscrepancy.WallData.A.Leaves02
import SpencerDiscrepancy.WallData.A.Leaves03
import SpencerDiscrepancy.WallData.A.Leaves04
import SpencerDiscrepancy.WallData.A.Leaves05
import SpencerDiscrepancy.WallData.A.Leaves06
import SpencerDiscrepancy.WallData.A.Leaves07
import SpencerDiscrepancy.WallData.A.Leaves08
import SpencerDiscrepancy.WallData.A.Leaves09
import SpencerDiscrepancy.WallData.A.Leaves10
import SpencerDiscrepancy.WallData.A.Leaves11
import SpencerDiscrepancy.WallData.A.Leaves12
import SpencerDiscrepancy.WallData.A.Leaves13
import SpencerDiscrepancy.WallData.A.Leaves14
import SpencerDiscrepancy.WallData.A.Leaves15
import SpencerDiscrepancy.WallData.A.Leaves16
import SpencerDiscrepancy.WallData.A.Leaves17
    
/-! The signed heat majorant on the entire wall interval. -/

namespace SpencerDiscrepancy.WallData.A

open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells

theorem majorant {x : ℝ} (hx : |x| ≤ Heat.wall) :
    wallDual (conjugate Profile.A validA) (477/200) (9/10) x ≤ Heat.eval Heat.termsA 0 x := by
  have h : ∀ y ∈ Set.Icc (0 : ℝ) (296/125),
      wallDual (conjugate Profile.A validA) (477/200) (9/10) y ≤ Heat.eval Heat.termsA 0 y :=
    (interval_union (interval_union (interval_union (interval_union (interval_union (interval_union (interval_union leaf0 leaf1) (interval_union leaf2 leaf3)) (interval_union (interval_union leaf4 leaf5) (interval_union leaf6 leaf7))) (interval_union (interval_union (interval_union leaf8 leaf9) (interval_union leaf10 leaf11)) (interval_union (interval_union leaf12 leaf13) (interval_union leaf14 (interval_union leaf15 leaf16))))) (interval_union (interval_union (interval_union (interval_union leaf17 leaf18) (interval_union leaf19 leaf20)) (interval_union (interval_union leaf21 leaf22) (interval_union leaf23 (interval_union leaf24 leaf25)))) (interval_union (interval_union (interval_union leaf26 leaf27) (interval_union leaf28 leaf29)) (interval_union (interval_union leaf30 leaf31) (interval_union leaf32 (interval_union leaf33 leaf34)))))) (interval_union (interval_union (interval_union (interval_union (interval_union leaf35 leaf36) (interval_union leaf37 leaf38)) (interval_union (interval_union leaf39 leaf40) (interval_union leaf41 leaf42))) (interval_union (interval_union (interval_union leaf43 leaf44) (interval_union leaf45 leaf46)) (interval_union (interval_union leaf47 leaf48) (interval_union leaf49 (interval_union leaf50 leaf51))))) (interval_union (interval_union (interval_union (interval_union leaf52 leaf53) (interval_union leaf54 leaf55)) (interval_union (interval_union leaf56 leaf57) (interval_union leaf58 (interval_union leaf59 leaf60)))) (interval_union (interval_union (interval_union leaf61 leaf62) (interval_union leaf63 leaf64)) (interval_union (interval_union leaf65 leaf66) (interval_union leaf67 (interval_union leaf68 leaf69))))))) (interval_union (interval_union (interval_union (interval_union (interval_union (interval_union leaf70 leaf71) (interval_union leaf72 leaf73)) (interval_union (interval_union leaf74 leaf75) (interval_union leaf76 leaf77))) (interval_union (interval_union (interval_union leaf78 leaf79) (interval_union leaf80 leaf81)) (interval_union (interval_union leaf82 leaf83) (interval_union leaf84 (interval_union leaf85 leaf86))))) (interval_union (interval_union (interval_union (interval_union leaf87 leaf88) (interval_union leaf89 leaf90)) (interval_union (interval_union leaf91 leaf92) (interval_union leaf93 (interval_union leaf94 leaf95)))) (interval_union (interval_union (interval_union leaf96 leaf97) (interval_union leaf98 leaf99)) (interval_union (interval_union leaf100 leaf101) (interval_union leaf102 (interval_union leaf103 leaf104)))))) (interval_union (interval_union (interval_union (interval_union (interval_union leaf105 leaf106) (interval_union leaf107 leaf108)) (interval_union (interval_union leaf109 leaf110) (interval_union leaf111 (interval_union leaf112 leaf113)))) (interval_union (interval_union (interval_union leaf114 leaf115) (interval_union leaf116 leaf117)) (interval_union (interval_union leaf118 leaf119) (interval_union leaf120 (interval_union leaf121 leaf122))))) (interval_union (interval_union (interval_union (interval_union leaf123 leaf124) (interval_union leaf125 leaf126)) (interval_union (interval_union leaf127 leaf128) (interval_union leaf129 (interval_union leaf130 leaf131)))) (interval_union (interval_union (interval_union leaf132 leaf133) (interval_union leaf134 leaf135)) (interval_union (interval_union leaf136 leaf137) (interval_union leaf138 (interval_union leaf139 leaf140))))))))
  rcases le_total 0 x with hp | hn
  · exact h x ⟨hp,by simpa [abs_of_nonneg hp,Heat.wall] using hx⟩
  · have hh := h (-x) ⟨neg_nonneg.mpr hn,by simpa [abs_of_nonpos hn,Heat.wall] using hx⟩
    rw [Heat.symmetricA] at hh
    simpa [wallDual,add_comm,sub_eq_add_neg] using hh

end SpencerDiscrepancy.WallData.A
