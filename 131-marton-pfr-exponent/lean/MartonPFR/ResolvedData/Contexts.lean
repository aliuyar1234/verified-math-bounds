import MartonPFR.ResolvedRows
import MartonPFR.SharedCatalogData.Table
import MartonPFR.R5Curves

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5KL

def commonContext : RowContext :=
  ⟨meanings,sharedMeanings,commonTargets.diagonal,commonTargets.general,curves.common⟩
def specialContext : RowContext := ⟨meanings,sharedMeanings,curves.base,⟨1133,250⟩,curves.special⟩

end MartonPFR.Certificate.R5Common
