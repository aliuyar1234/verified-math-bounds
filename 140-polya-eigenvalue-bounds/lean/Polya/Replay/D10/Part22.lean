import Polya.Bernstein.D10.Part22
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified176 : Accepted model limits Polya.Shell.D10.segments 176 := by
  refine ⟨geometry176, factors176, ?_⟩
  rw [linked_checked, shell176_checked]
  convert shell176_accepted using 1 <;> decide +kernel

private theorem verified177 : Accepted model limits Polya.Shell.D10.segments 177 := by
  refine ⟨geometry177, factors177, ?_⟩
  rw [linked_checked, shell177_checked]
  convert shell177_accepted using 1 <;> decide +kernel

private theorem verified178 : Accepted model limits Polya.Shell.D10.segments 178 := by
  refine ⟨geometry178, factors178, ?_⟩
  rw [linked_checked, shell178_checked]
  convert shell178_accepted using 1 <;> decide +kernel

theorem range22 : CheckedRange model limits Polya.Shell.D10.segments 176 179 :=
  (CheckedRange.join (CheckedRange.one verified176) (CheckedRange.join (CheckedRange.one verified177) (CheckedRange.one verified178)))

end Polya.Bernstein.D10
