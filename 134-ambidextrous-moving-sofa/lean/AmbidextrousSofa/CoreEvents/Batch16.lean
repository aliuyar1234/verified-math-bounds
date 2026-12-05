import AmbidextrousSofa.CoreQueries.Batch16
import AmbidextrousSofa.CoreCatalog

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rows80 : event80.check physicalCatalog s80=true := by decide +kernel

theorem rows81 : event81.check physicalCatalog s81=true := by decide +kernel

theorem rows82 : event82.check physicalCatalog s82=true := by decide +kernel

theorem rows84 : event84.check physicalCatalog s84=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreTree
