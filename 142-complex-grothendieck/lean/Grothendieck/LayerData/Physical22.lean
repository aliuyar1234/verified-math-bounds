import Grothendieck.SpectrumData.Columns22
import Grothendieck.LayerData.FromEnergy22

namespace Grothendieck.Harmonic.Data

theorem fitted22 : RowFits physicalInput (rows 13) (Frozen.rows 13) :=
  fittedFromEnergy22 physicalInput columns22.correct

end Grothendieck.Harmonic.Data
