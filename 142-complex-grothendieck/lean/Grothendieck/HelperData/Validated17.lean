import Grothendieck.StoredHelpers
import Grothendieck.TickValidation
import Grothendieck.FrozenTicks
import Grothendieck.HelperData.Row17Positive
import Grothendieck.HelperData.Row17Signed

namespace Grothendieck.Harmonic.Data

fit_vector fitsPositive17 Frozen.positive17 360 row17Positive.vector
fit_vector fitsSigned17 Frozen.signed17 360 row17Signed.vector

theorem fitted17 (t : RadialInput) : RowFits t (rows 8) (Frozen.rows 8) :=
  helperFitsOfEncodings t (rows 8).helperInput (rows_valid 8) (integralHelper_rows 8)
    Frozen.signed17 Frozen.positive17 row17Signed row17Positive fitsSigned17 fitsPositive17

end Grothendieck.Harmonic.Data
