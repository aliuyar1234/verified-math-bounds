import AmbidextrousSofa.CoreQueries.Batch01
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows5 : event5.check physicalCatalog s5=true := by decide +kernel

theorem rows7 : event7.check physicalCatalog s7=true := by decide +kernel

theorem rows8 : event8.check physicalCatalog s8=true := by decide +kernel

theorem rows9 : event9.check physicalCatalog s9=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
