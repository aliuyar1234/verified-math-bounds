import AmbidextrousSofa.CoreQueries.Batch24
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows120 : event120.check physicalCatalog s120=true := by decide +kernel

theorem rows122 : event122.check physicalCatalog s122=true := by decide +kernel

theorem rows123 : event123.check physicalCatalog s123=true := by decide +kernel

theorem rows124 : event124.check physicalCatalog s124=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
