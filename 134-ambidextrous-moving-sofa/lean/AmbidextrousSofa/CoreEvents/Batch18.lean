import AmbidextrousSofa.CoreQueries.Batch18
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows90 : event90.check physicalCatalog s90=true := by decide +kernel

theorem rows91 : event91.check physicalCatalog s91=true := by decide +kernel

theorem rows92 : event92.check physicalCatalog s92=true := by decide +kernel

theorem rows94 : event94.check physicalCatalog s94=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
