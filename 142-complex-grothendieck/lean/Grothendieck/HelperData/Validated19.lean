import Grothendieck.StoredHelpers
import Grothendieck.TickValidation
import Grothendieck.FrozenTicks
import Grothendieck.HelperData.Row19Positive
import Grothendieck.HelperData.Row19Signed

namespace Grothendieck.Harmonic.Data

fit_vector fitsPositive19 Frozen.positive19 360 row19Positive.vector
fit_vector fitsSigned19 Frozen.signed19 360 row19Signed.vector

theorem fitted19 (t : RadialInput) : RowFits t (rows 10) (Frozen.rows 10) :=
  helperFitsOfEncodings t (rows 10).helperInput (rows_valid 10) (integralHelper_rows 10)
    Frozen.signed19 Frozen.positive19 row19Signed row19Positive fitsSigned19 fitsPositive19

end Grothendieck.Harmonic.Data
