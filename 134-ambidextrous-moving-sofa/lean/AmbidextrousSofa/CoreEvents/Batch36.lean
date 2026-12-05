import AmbidextrousSofa.CoreQueries.Batch36
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows180 : event180.check physicalCatalog s180=true := by decide +kernel

theorem rows181 : event181.check physicalCatalog s181=true := by decide +kernel

theorem rows182 : event182.check physicalCatalog s182=true := by decide +kernel

theorem rows183 : event183.check physicalCatalog s183=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
