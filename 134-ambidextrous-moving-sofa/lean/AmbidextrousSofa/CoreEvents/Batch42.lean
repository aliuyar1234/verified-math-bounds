import AmbidextrousSofa.CoreQueries.Batch42
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows210 : event210.check physicalCatalog s210=true := by decide +kernel

theorem rows211 : event211.check physicalCatalog s211=true := by decide +kernel

theorem rows212 : event212.check physicalCatalog s212=true := by decide +kernel

theorem rows213 : event213.check physicalCatalog s213=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
