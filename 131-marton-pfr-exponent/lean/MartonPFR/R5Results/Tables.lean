import MartonPFR.StageConsequences
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open R5KL

def contraction : KLCap := ⟨999999,1000000⟩
def improvedTargets : CommonTargets := ⟨⟨806147,200000⟩,⟨4531511,1000000⟩,curves.common⟩
theorem tablesOK : TablesCompatible meanings sharedMeanings := by
  rw [meanings_eq_fast,shared_eq_fast]
  decide +kernel

end MartonPFR.Certificate.R5Common
