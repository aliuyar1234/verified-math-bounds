import AmbidextrousSofa.CoreQueries.Batch50
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows250 : event250.check physicalCatalog s250=true := by decide +kernel

theorem rows251 : event251.check physicalCatalog s251=true := by decide +kernel

theorem rows253 : event253.check physicalCatalog s253=true := by decide +kernel

theorem rows254 : event254.check physicalCatalog s254=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
