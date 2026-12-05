import AmbidextrousSofa.CoreQueries.Batch28
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows140 : event140.check physicalCatalog s140=true := by decide +kernel

theorem rows142 : event142.check physicalCatalog s142=true := by decide +kernel

theorem rows143 : event143.check physicalCatalog s143=true := by decide +kernel

theorem rows144 : event144.check physicalCatalog s144=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
