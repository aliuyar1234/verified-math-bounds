import Grothendieck.StoredHelpers
import Grothendieck.TickValidation
import Grothendieck.FrozenTicks
import Grothendieck.HelperData.Row08Positive
import Grothendieck.HelperData.Row08Signed

namespace Grothendieck.Harmonic.Data

stored_helper storedPos8 row08Positive row08Positive_p0 3 true
stored_helper storedNeg8 row08Signed row08Signed_p0 3 false
fit_vector fitsPositive8 Frozen.positive8 360 storedPos8.vector
fit_vector fitsSigned8 Frozen.signed8 360 storedNeg8.vector

theorem fitted8 (t : RadialInput) : RowFits t (rows 3) (Frozen.rows 3) :=
  helperFitsOfEncodings t (rows 3).helperInput (rows_valid 3) (integralHelper_rows 3)
    Frozen.signed8 Frozen.positive8 storedNeg8 storedPos8 fitsSigned8 fitsPositive8

end Grothendieck.Harmonic.Data
