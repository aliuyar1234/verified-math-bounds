import Grothendieck.LayerData.Fits23

namespace Grothendieck.Harmonic.Data

theorem fittedFromEnergy23 (t : RadialInput)
    (physical : ∀ D E, D+E<2*173 →
      columnTicks (energy23[E]?.getD 0) D E=tickSum t shifts23 D E) :
    RowFits t (rows 14) (Frozen.rows 14) := by
  have hp : mildCov.first=3/40 := by norm_num [CovNumbers.first,mildCov]
  have hq : mildCov.second=1/40 := by norm_num [CovNumbers.second,mildCov]
  have hc : (Row.angular mildCov.first mildCov.second mildCov.neg shifts23).count=173 := by
    norm_num [Row.count,hp]
  have ht : angularTail mildCov.first=86/100000000 := by norm_num [angularTail,hp]
  have hh := fittedLayers t shifts23 mildCov (⟨energy23,physical⟩ : EnergyColumns t shifts23 173)
    layerBank23 Frozen.angular23 (by decide) (by decide) (by decide) (by decide) hc layerFits23
  rw [ht,hp,hq] at hh
  exact hh

end Grothendieck.Harmonic.Data
