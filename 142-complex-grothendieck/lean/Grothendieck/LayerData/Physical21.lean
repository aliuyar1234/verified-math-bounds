import Grothendieck.SpectrumData.Columns21
import Grothendieck.LayerData.FromEnergy21

namespace Grothendieck.Harmonic.Data

theorem fitted21 : RowFits physicalInput (rows 12) (Frozen.rows 12) :=
  fittedFromEnergy21 physicalInput columns21.correct

end Grothendieck.Harmonic.Data
