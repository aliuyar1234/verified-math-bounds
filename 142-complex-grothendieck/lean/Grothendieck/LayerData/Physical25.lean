import Grothendieck.SpectrumData.Columns25
import Grothendieck.LayerData.FromEnergy25

namespace Grothendieck.Harmonic.Data

theorem fitted25 : RowFits physicalInput (rows 15) (Frozen.rows 15) :=
  fittedFromEnergy25 physicalInput columns25.correct

end Grothendieck.Harmonic.Data
