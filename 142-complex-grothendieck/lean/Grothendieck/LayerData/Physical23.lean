import Grothendieck.SpectrumData.Columns23
import Grothendieck.LayerData.FromEnergy23

namespace Grothendieck.Harmonic.Data

theorem fitted23 : RowFits physicalInput (rows 14) (Frozen.rows 14) :=
  fittedFromEnergy23 physicalInput columns23.correct

end Grothendieck.Harmonic.Data
