import Grothendieck.StoredHelpers
import Grothendieck.TickValidation
import Grothendieck.FrozenTicks
import Grothendieck.HelperData.Row00Positive
import Grothendieck.HelperData.Row00Signed

namespace Grothendieck.Harmonic.Data

stored_helper storedPos0 row00Positive row00Positive_p0 0 true
stored_helper storedNeg0 row00Signed row00Signed_p0 0 false
fit_vector fitsPositive0 Frozen.positive0 360 storedPos0.vector
fit_vector fitsSigned0 Frozen.signed0 360 storedNeg0.vector

theorem fitted0 (t : RadialInput) : RowFits t (rows 0) (Frozen.rows 0) :=
  helperFitsOfEncodings t (rows 0).helperInput (rows_valid 0) (integralHelper_rows 0)
    Frozen.signed0 Frozen.positive0 storedNeg0 storedPos0 fitsSigned0 fitsPositive0

end Grothendieck.Harmonic.Data
