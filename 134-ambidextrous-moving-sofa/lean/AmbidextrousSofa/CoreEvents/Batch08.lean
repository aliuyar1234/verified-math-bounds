import AmbidextrousSofa.CoreQueries.Batch08
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows41 : event41.check physicalCatalog s41=true := by decide +kernel

theorem rows42 : event42.check physicalCatalog s42=true := by decide +kernel

theorem rows43 : event43.check physicalCatalog s43=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
