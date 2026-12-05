import AmbidextrousSofa.CoreQueries.Batch40
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows200 : event200.check physicalCatalog s200=true := by decide +kernel

theorem rows201 : event201.check physicalCatalog s201=true := by decide +kernel

theorem rows202 : event202.check physicalCatalog s202=true := by decide +kernel

theorem rows203 : event203.check physicalCatalog s203=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
