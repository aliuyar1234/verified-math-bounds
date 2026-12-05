import AmbidextrousSofa.CoreQueries.Batch04
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows20 : event20.check physicalCatalog s20=true := by decide +kernel

theorem rows21 : event21.check physicalCatalog s21=true := by decide +kernel

theorem rows23 : event23.check physicalCatalog s23=true := by decide +kernel

theorem rows24 : event24.check physicalCatalog s24=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
