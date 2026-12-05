import AmbidextrousSofa.CoreQueries.Batch06
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows30 : event30.check physicalCatalog s30=true := by decide +kernel

theorem rows31 : event31.check physicalCatalog s31=true := by decide +kernel

theorem rows33 : event33.check physicalCatalog s33=true := by decide +kernel

theorem rows34 : event34.check physicalCatalog s34=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
