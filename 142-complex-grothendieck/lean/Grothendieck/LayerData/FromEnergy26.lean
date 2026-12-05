import Grothendieck.LayerData.Fits26

namespace Grothendieck.Harmonic.Data

theorem fittedFromEnergy26 (t : RadialInput)
    (physical : ∀ D E, D+E<2*610 →
      columnTicks (energy26[E]?.getD 0) D E=tickSum t shifts26 D E) :
    RowFits t (rows 16) (Frozen.rows 16) := by
  have hp : strongCov.first=114/125 := by norm_num [CovNumbers.first,strongCov]
  have hq : strongCov.second=3/250 := by norm_num [CovNumbers.second,strongCov]
  have hc : (Row.angular strongCov.first strongCov.second strongCov.neg shifts26).count=610 := by
    norm_num [Row.count,hp]
  have ht : angularTail strongCov.first=856/100000000 := by norm_num [angularTail,hp]
  have hh := fittedLayers t shifts26 strongCov (⟨energy26,physical⟩ : EnergyColumns t shifts26 610)
    layerBank26 Frozen.angular26 (by decide) (by decide) (by decide) (by decide) hc layerFits26
  rw [ht,hp,hq] at hh
  exact hh

end Grothendieck.Harmonic.Data
