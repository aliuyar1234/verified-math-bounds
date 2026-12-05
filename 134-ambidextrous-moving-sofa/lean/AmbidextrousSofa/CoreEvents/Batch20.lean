import AmbidextrousSofa.CoreQueries.Batch20
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows100 : event100.check physicalCatalog s100=true := by decide +kernel

theorem rows102 : event102.check physicalCatalog s102=true := by decide +kernel

theorem rows103 : event103.check physicalCatalog s103=true := by decide +kernel

theorem rows104 : event104.check physicalCatalog s104=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
