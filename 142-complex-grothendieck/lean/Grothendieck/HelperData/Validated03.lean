import Grothendieck.StoredHelpers
import Grothendieck.TickValidation
import Grothendieck.FrozenTicks
import Grothendieck.HelperData.Row03Positive
import Grothendieck.HelperData.Row03Signed

namespace Grothendieck.Harmonic.Data

fit_vector fitsPositive3 Frozen.positive3 360 row03Positive.vector
fit_vector fitsSigned3 Frozen.signed3 360 row03Signed.vector

theorem fitted3 (t : RadialInput) : RowFits t (rows 1) (Frozen.rows 1) :=
  helperFitsOfEncodings t (rows 1).helperInput (rows_valid 1) (integralHelper_rows 1)
    Frozen.signed3 Frozen.positive3 row03Signed row03Positive fitsSigned3 fitsPositive3

end Grothendieck.Harmonic.Data
