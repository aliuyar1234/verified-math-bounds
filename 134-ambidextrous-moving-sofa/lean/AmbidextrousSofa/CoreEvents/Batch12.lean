import AmbidextrousSofa.CoreQueries.Batch12
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows60 : event60.check physicalCatalog s60=true := by decide +kernel

theorem rows61 : event61.check physicalCatalog s61=true := by decide +kernel

theorem rows63 : event63.check physicalCatalog s63=true := by decide +kernel

theorem rows64 : event64.check physicalCatalog s64=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
