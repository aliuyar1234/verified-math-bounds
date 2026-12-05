import Grothendieck.LayerData.Fits25

namespace Grothendieck.Harmonic.Data

theorem fittedFromEnergy25 (t : RadialInput)
    (physical : ∀ D E, D+E<2*610 →
      columnTicks (energy25[E]?.getD 0) D E=tickSum t shifts25 D E) :
    RowFits t (rows 15) (Frozen.rows 15) := by
  have hp : strongCov.first=114/125 := by norm_num [CovNumbers.first,strongCov]
  have hq : strongCov.second=3/250 := by norm_num [CovNumbers.second,strongCov]
  have hc : (Row.angular strongCov.first strongCov.second strongCov.neg shifts25).count=610 := by
    norm_num [Row.count,hp]
  have ht : angularTail strongCov.first=856/100000000 := by norm_num [angularTail,hp]
  have hh := fittedLayers t shifts25 strongCov (⟨energy25,physical⟩ : EnergyColumns t shifts25 610)
    layerBank25 Frozen.angular25 (by decide) (by decide) (by decide) (by decide) hc layerFits25
  rw [ht,hp,hq] at hh
  exact hh

end Grothendieck.Harmonic.Data
