import Grothendieck.StoredHelpers
import Grothendieck.TickValidation
import Grothendieck.FrozenTicks
import Grothendieck.HelperData.Row13Positive

namespace Grothendieck.Harmonic.Data

noncomputable def positiveAsSigned13 : HelperEncoding (rows 6).helperInput false :=
  row13Positive.positiveAsSigned (by decide +kernel)

fit_vector fitsPositive13 Frozen.positive13 360 row13Positive.vector
theorem fitsSigned13 : FitsVector positiveAsSigned13.vector Frozen.signed13 360 := fitsPositive13

theorem fitted13 (t : RadialInput) : RowFits t (rows 6) (Frozen.rows 6) :=
  helperFitsOfEncodings t (rows 6).helperInput (rows_valid 6) (integralHelper_rows 6)
    Frozen.signed13 Frozen.positive13 positiveAsSigned13 row13Positive fitsSigned13 fitsPositive13

end Grothendieck.Harmonic.Data
