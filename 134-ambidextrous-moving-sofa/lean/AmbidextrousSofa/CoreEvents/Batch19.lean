import AmbidextrousSofa.CoreQueries.Batch19
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows95 : event95.check physicalCatalog s95=true := by decide +kernel

theorem rows96 : event96.check physicalCatalog s96=true := by decide +kernel

theorem rows97 : event97.check physicalCatalog s97=true := by decide +kernel

theorem rows98 : event98.check physicalCatalog s98=true := by decide +kernel

theorem rows99 : event99.check physicalCatalog s99=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
