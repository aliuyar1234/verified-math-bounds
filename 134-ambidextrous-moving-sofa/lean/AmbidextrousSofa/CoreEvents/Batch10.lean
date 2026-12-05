import AmbidextrousSofa.CoreQueries.Batch10
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows50 : event50.check physicalCatalog s50=true := by decide +kernel

theorem rows51 : event51.check physicalCatalog s51=true := by decide +kernel

theorem rows52 : event52.check physicalCatalog s52=true := by decide +kernel

theorem rows54 : event54.check physicalCatalog s54=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
