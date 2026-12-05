import Grothendieck.StoredHelpers
import Grothendieck.TickValidation
import Grothendieck.FrozenTicks
import Grothendieck.HelperData.Row07Positive
import Grothendieck.HelperData.Row07Signed

namespace Grothendieck.Harmonic.Data

stored_helper storedPos7 row07Positive row07Positive_p0 2 true
stored_helper storedNeg7 row07Signed row07Signed_p0 2 false
fit_vector fitsPositive7 Frozen.positive7 360 storedPos7.vector
fit_vector fitsSigned7 Frozen.signed7 360 storedNeg7.vector

theorem fitted7 (t : RadialInput) : RowFits t (rows 2) (Frozen.rows 2) :=
  helperFitsOfEncodings t (rows 2).helperInput (rows_valid 2) (integralHelper_rows 2)
    Frozen.signed7 Frozen.positive7 storedNeg7 storedPos7 fitsSigned7 fitsPositive7

end Grothendieck.Harmonic.Data
