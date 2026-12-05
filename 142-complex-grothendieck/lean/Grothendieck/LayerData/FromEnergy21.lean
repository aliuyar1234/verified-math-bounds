import Grothendieck.LayerData.Fits21

namespace Grothendieck.Harmonic.Data

theorem fittedFromEnergy21 (t : RadialInput)
    (physical : ∀ D E, D+E<2*610 →
      columnTicks (energy21[E]?.getD 0) D E=tickSum t shifts21 D E) :
    RowFits t (rows 12) (Frozen.rows 12) := by
  have hp : strongCov.first=114/125 := by norm_num [CovNumbers.first,strongCov]
  have hq : strongCov.second=3/250 := by norm_num [CovNumbers.second,strongCov]
  have hc : (Row.angular strongCov.first strongCov.second strongCov.neg shifts21).count=610 := by
    norm_num [Row.count,hp]
  have ht : angularTail strongCov.first=856/100000000 := by norm_num [angularTail,hp]
  have hh := fittedLayers t shifts21 strongCov (⟨energy21,physical⟩ : EnergyColumns t shifts21 610)
    layerBank21 Frozen.angular21 (by decide) (by decide) (by decide) (by decide) hc layerFits21
  rw [ht,hp,hq] at hh
  exact hh

end Grothendieck.Harmonic.Data
