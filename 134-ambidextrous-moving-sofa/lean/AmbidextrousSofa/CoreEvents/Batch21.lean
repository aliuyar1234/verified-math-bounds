import AmbidextrousSofa.CoreQueries.Batch21
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows105 : event105.check physicalCatalog s105=true := by decide +kernel

theorem rows106 : event106.check physicalCatalog s106=true := by decide +kernel

theorem rows107 : event107.check physicalCatalog s107=true := by decide +kernel

theorem rows108 : event108.check physicalCatalog s108=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
