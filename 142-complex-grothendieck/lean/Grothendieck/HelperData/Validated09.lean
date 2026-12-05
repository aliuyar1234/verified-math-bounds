import Grothendieck.StoredHelpers
import Grothendieck.TickValidation
import Grothendieck.FrozenTicks
import Grothendieck.HelperData.Row09Positive
import Grothendieck.HelperData.Row09Signed

namespace Grothendieck.Harmonic.Data

stored_helper storedPos9 row09Positive row09Positive_p0 4 true
stored_helper storedNeg9 row09Signed row09Signed_p0 4 false
fit_vector fitsPositive9 Frozen.positive9 360 storedPos9.vector
fit_vector fitsSigned9 Frozen.signed9 360 storedNeg9.vector

theorem fitted9 (t : RadialInput) : RowFits t (rows 4) (Frozen.rows 4) :=
  helperFitsOfEncodings t (rows 4).helperInput (rows_valid 4) (integralHelper_rows 4)
    Frozen.signed9 Frozen.positive9 storedNeg9 storedPos9 fitsSigned9 fitsPositive9

end Grothendieck.Harmonic.Data
