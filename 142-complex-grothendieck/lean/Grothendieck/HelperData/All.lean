import Grothendieck.FrozenDebt
import Grothendieck.HelperData.Validated00
import Grothendieck.HelperData.Validated03
import Grothendieck.HelperData.Validated07
import Grothendieck.HelperData.Validated08
import Grothendieck.HelperData.Validated09
import Grothendieck.HelperData.Validated12
import Grothendieck.HelperData.Validated13
import Grothendieck.HelperData.Validated14
import Grothendieck.HelperData.Validated17
import Grothendieck.HelperData.Validated18
import Grothendieck.HelperData.Validated19
import Grothendieck.HelperData.Validated20

namespace Grothendieck.Harmonic.Data

theorem comparison_of_angular_rows (t : RadialInput)
    (h21 : RowFits t (rows 12) (Frozen.rows 12))
    (h22 : RowFits t (rows 13) (Frozen.rows 13))
    (h23 : RowFits t (rows 14) (Frozen.rows 14))
    (h25 : RowFits t (rows 15) (Frozen.rows 15))
    (h26 : RowFits t (rows 16) (Frozen.rows 16))
    : IsGrothendieckBound (candidate : ℝ) ∧ complexGrothendieckConstant ≤ candidate ∧
      complexGrothendieckConstant < haagerupGamma⁻¹ := by
  apply comparison_of_rounded_debt t Frozen.rows _ Frozen.debt_le
  intro i
  fin_cases i
  · exact fitted0 t
  · exact fitted3 t
  · exact fitted7 t
  · exact fitted8 t
  · exact fitted9 t
  · exact fitted12 t
  · exact fitted13 t
  · exact fitted14 t
  · exact fitted17 t
  · exact fitted18 t
  · exact fitted19 t
  · exact fitted20 t
  · exact h21
  · exact h22
  · exact h23
  · exact h25
  · exact h26

end Grothendieck.Harmonic.Data
