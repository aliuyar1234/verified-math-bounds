import Grothendieck.StoredHelpers
import Grothendieck.TickValidation
import Grothendieck.FrozenTicks
import Grothendieck.HelperData.Row20Positive
import Grothendieck.HelperData.Row20Signed

namespace Grothendieck.Harmonic.Data

fit_vector fitsPositive20 Frozen.positive20 360 row20Positive.vector
fit_vector fitsSigned20 Frozen.signed20 360 row20Signed.vector

theorem fitted20 (t : RadialInput) : RowFits t (rows 11) (Frozen.rows 11) :=
  helperFitsOfEncodings t (rows 11).helperInput (rows_valid 11) (integralHelper_rows 11)
    Frozen.signed20 Frozen.positive20 row20Signed row20Positive fitsSigned20 fitsPositive20

end Grothendieck.Harmonic.Data
