import AmbidextrousSofa.CoreQueries.Batch00
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows0 : event0.check physicalCatalog s0=true := by decide +kernel

theorem rows1 : event1.check physicalCatalog s1=true := by decide +kernel

theorem rows2 : event2.check physicalCatalog s2=true := by decide +kernel

theorem rows3 : event3.check physicalCatalog s3=true := by decide +kernel

theorem rows4 : event4.check physicalCatalog s4=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
