import Grothendieck.StoredHelpers
import Grothendieck.TickValidation
import Grothendieck.FrozenTicks
import Grothendieck.HelperData.First

namespace Grothendieck.Harmonic.Data

noncomputable def positiveAsSigned12 : HelperEncoding (rows 5).helperInput false :=
  positive12.positiveAsSigned (by decide +kernel)

fit_vector fitsPositive12 Frozen.positive12 360 positive12.vector
theorem fitsSigned12 : FitsVector positiveAsSigned12.vector Frozen.signed12 360 := fitsPositive12

theorem fitted12 (t : RadialInput) : RowFits t (rows 5) (Frozen.rows 5) :=
  helperFitsOfEncodings t (rows 5).helperInput (rows_valid 5) (integralHelper_rows 5)
    Frozen.signed12 Frozen.positive12 positiveAsSigned12 positive12 fitsSigned12 fitsPositive12

end Grothendieck.Harmonic.Data
