import AmbidextrousSofa.CoreQueries.Batch02
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows11 : event11.check physicalCatalog s11=true := by decide +kernel

theorem rows12 : event12.check physicalCatalog s12=true := by decide +kernel

theorem rows13 : event13.check physicalCatalog s13=true := by decide +kernel

theorem rows14 : event14.check physicalCatalog s14=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
