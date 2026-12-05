import Grothendieck.LayerData.Tick25P0
import Grothendieck.LayerData.Tick25P1
import Grothendieck.LayerData.Tick25P2
import Grothendieck.LayerData.Tick25P3

namespace Grothendieck.Harmonic.Data

theorem layerFits25 : Checks (fitsLayerTick strongCov 610 layerBank25.words Frozen.angular25) 0 610 :=
  (Checks.append tickFit25p0 (Checks.append tickFit25p1 (Checks.append tickFit25p2 tickFit25p3)))

end Grothendieck.Harmonic.Data
