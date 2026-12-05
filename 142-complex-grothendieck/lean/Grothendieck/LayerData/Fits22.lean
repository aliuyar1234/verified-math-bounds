import Grothendieck.LayerData.Tick22P0
import Grothendieck.LayerData.Tick22P1
import Grothendieck.LayerData.Tick22P2
import Grothendieck.LayerData.Tick22P3

namespace Grothendieck.Harmonic.Data

theorem layerFits22 : Checks (fitsLayerTick strongCov 610 layerBank22.words Frozen.angular22) 0 610 :=
  (Checks.append tickFit22p0 (Checks.append tickFit22p1 (Checks.append tickFit22p2 tickFit22p3)))

end Grothendieck.Harmonic.Data
