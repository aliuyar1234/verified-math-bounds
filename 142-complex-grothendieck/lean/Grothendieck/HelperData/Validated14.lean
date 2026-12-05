import Grothendieck.StoredHelpers
import Grothendieck.TickValidation
import Grothendieck.FrozenTicks
import Grothendieck.HelperData.Row14Positive

namespace Grothendieck.Harmonic.Data

noncomputable def positiveAsSigned14 : HelperEncoding (rows 7).helperInput false :=
  row14Positive.positiveAsSigned (by decide +kernel)

fit_vector fitsPositive14 Frozen.positive14 360 row14Positive.vector
theorem fitsSigned14 : FitsVector positiveAsSigned14.vector Frozen.signed14 360 := fitsPositive14

theorem fitted14 (t : RadialInput) : RowFits t (rows 7) (Frozen.rows 7) :=
  helperFitsOfEncodings t (rows 7).helperInput (rows_valid 7) (integralHelper_rows 7)
    Frozen.signed14 Frozen.positive14 positiveAsSigned14 row14Positive fitsSigned14 fitsPositive14

end Grothendieck.Harmonic.Data
