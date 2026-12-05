import Grothendieck.SpectrumData.Banks23

namespace Grothendieck.Harmonic.Data

check_energy_columns energy23_correct 173 banks23_raw energy23

noncomputable def columns23 : EnergyColumns physicalInput shifts23 173 :=
  banks23.columns energy23 energy23_correct

end Grothendieck.Harmonic.Data
