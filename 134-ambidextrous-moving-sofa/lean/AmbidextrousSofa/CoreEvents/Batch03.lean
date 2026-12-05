import AmbidextrousSofa.CoreQueries.Batch03
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows15 : event15.check physicalCatalog s15=true := by decide +kernel

theorem rows16 : event16.check physicalCatalog s16=true := by decide +kernel

theorem rows17 : event17.check physicalCatalog s17=true := by decide +kernel

theorem rows19 : event19.check physicalCatalog s19=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
