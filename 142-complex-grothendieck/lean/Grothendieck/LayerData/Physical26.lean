import Grothendieck.SpectrumData.Columns26
import Grothendieck.LayerData.FromEnergy26

namespace Grothendieck.Harmonic.Data

theorem fitted26 : RowFits physicalInput (rows 16) (Frozen.rows 16) :=
  fittedFromEnergy26 physicalInput columns26.correct

end Grothendieck.Harmonic.Data
