import Grothendieck.LayerData.Tick26P0
import Grothendieck.LayerData.Tick26P1
import Grothendieck.LayerData.Tick26P2
import Grothendieck.LayerData.Tick26P3

namespace Grothendieck.Harmonic.Data

theorem layerFits26 : Checks (fitsLayerTick strongCov 610 layerBank26.words Frozen.angular26) 0 610 :=
  (Checks.append tickFit26p0 (Checks.append tickFit26p1 (Checks.append tickFit26p2 tickFit26p3)))

end Grothendieck.Harmonic.Data
