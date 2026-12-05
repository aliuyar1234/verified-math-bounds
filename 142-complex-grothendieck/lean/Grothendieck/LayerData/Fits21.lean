import Grothendieck.LayerData.Tick21P0
import Grothendieck.LayerData.Tick21P1
import Grothendieck.LayerData.Tick21P2
import Grothendieck.LayerData.Tick21P3

namespace Grothendieck.Harmonic.Data

theorem layerFits21 : Checks (fitsLayerTick strongCov 610 layerBank21.words Frozen.angular21) 0 610 :=
  (Checks.append tickFit21p0 (Checks.append tickFit21p1 (Checks.append tickFit21p2 tickFit21p3)))

end Grothendieck.Harmonic.Data
