import Grothendieck.LayerData.Fits22

namespace Grothendieck.Harmonic.Data

theorem fittedFromEnergy22 (t : RadialInput)
    (physical : ∀ D E, D+E<2*610 →
      columnTicks (energy22[E]?.getD 0) D E=tickSum t shifts22 D E) :
    RowFits t (rows 13) (Frozen.rows 13) := by
  have hp : strongCov.first=114/125 := by norm_num [CovNumbers.first,strongCov]
  have hq : strongCov.second=3/250 := by norm_num [CovNumbers.second,strongCov]
  have hc : (Row.angular strongCov.first strongCov.second strongCov.neg shifts22).count=610 := by
    norm_num [Row.count,hp]
  have ht : angularTail strongCov.first=856/100000000 := by norm_num [angularTail,hp]
  have hh := fittedLayers t shifts22 strongCov (⟨energy22,physical⟩ : EnergyColumns t shifts22 610)
    layerBank22 Frozen.angular22 (by decide) (by decide) (by decide) (by decide) hc layerFits22
  rw [ht,hp,hq] at hh
  exact hh

end Grothendieck.Harmonic.Data
