import Grothendieck.StoredHelpers
import Grothendieck.TickValidation
import Grothendieck.FrozenTicks
import Grothendieck.HelperData.Row18Positive
import Grothendieck.HelperData.Row18Signed

namespace Grothendieck.Harmonic.Data

fit_vector fitsPositive18 Frozen.positive18 360 row18Positive.vector
fit_vector fitsSigned18 Frozen.signed18 360 row18Signed.vector

theorem fitted18 (t : RadialInput) : RowFits t (rows 9) (Frozen.rows 9) :=
  helperFitsOfEncodings t (rows 9).helperInput (rows_valid 9) (integralHelper_rows 9)
    Frozen.signed18 Frozen.positive18 row18Signed row18Positive fitsSigned18 fitsPositive18

end Grothendieck.Harmonic.Data
