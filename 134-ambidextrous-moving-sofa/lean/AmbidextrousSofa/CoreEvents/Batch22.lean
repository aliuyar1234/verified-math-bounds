import AmbidextrousSofa.CoreQueries.Batch22
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows110 : event110.check physicalCatalog s110=true := by decide +kernel

theorem rows111 : event111.check physicalCatalog s111=true := by decide +kernel

theorem rows112 : event112.check physicalCatalog s112=true := by decide +kernel

theorem rows114 : event114.check physicalCatalog s114=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
