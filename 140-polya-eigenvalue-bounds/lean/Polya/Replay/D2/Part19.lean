import Polya.Bernstein.D2.Part19
import Polya.ReplayResult
import Polya.Shell.D2

namespace Polya.Bernstein.D2
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified152 : Accepted model limits Polya.Shell.D2.segments 152 := by
  refine ⟨geometry152, factors152, ?_⟩
  rw [linked_checked, shell152_checked]
  convert shell152_accepted using 1 <;> decide +kernel

private theorem verified153 : Accepted model limits Polya.Shell.D2.segments 153 := by
  refine ⟨geometry153, factors153, ?_⟩
  rw [linked_checked, shell153_checked]
  convert shell153_accepted using 1 <;> decide +kernel

theorem range19 : CheckedRange model limits Polya.Shell.D2.segments 152 154 :=
  (CheckedRange.join (CheckedRange.one verified152) (CheckedRange.one verified153))

end Polya.Bernstein.D2
