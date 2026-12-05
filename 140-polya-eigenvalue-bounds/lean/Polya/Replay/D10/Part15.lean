import Polya.Bernstein.D10.Part15
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified120 : Accepted model limits Polya.Shell.D10.segments 120 := by
  refine ⟨geometry120, factors120, ?_⟩
  rw [linked_checked, shell120_checked]
  convert shell120_accepted using 1 <;> decide +kernel

private theorem verified121 : Accepted model limits Polya.Shell.D10.segments 121 := by
  refine ⟨geometry121, factors121, ?_⟩
  rw [linked_checked, shell121_checked]
  convert shell121_accepted using 1 <;> decide +kernel

private theorem verified122 : Accepted model limits Polya.Shell.D10.segments 122 := by
  refine ⟨geometry122, factors122, ?_⟩
  rw [linked_checked, shell122_checked]
  convert shell122_accepted using 1 <;> decide +kernel

private theorem verified123 : Accepted model limits Polya.Shell.D10.segments 123 := by
  refine ⟨geometry123, factors123, ?_⟩
  rw [linked_checked, shell123_checked]
  convert shell123_accepted using 1 <;> decide +kernel

private theorem verified124 : Accepted model limits Polya.Shell.D10.segments 124 := by
  refine ⟨geometry124, factors124, ?_⟩
  rw [linked_checked, shell124_checked]
  convert shell124_accepted using 1 <;> decide +kernel

private theorem verified125 : Accepted model limits Polya.Shell.D10.segments 125 := by
  refine ⟨geometry125, factors125, ?_⟩
  rw [linked_checked, shell125_checked]
  convert shell125_accepted using 1 <;> decide +kernel

private theorem verified126 : Accepted model limits Polya.Shell.D10.segments 126 := by
  refine ⟨geometry126, factors126, ?_⟩
  rw [linked_checked, shell126_checked]
  convert shell126_accepted using 1 <;> decide +kernel

private theorem verified127 : Accepted model limits Polya.Shell.D10.segments 127 := by
  refine ⟨geometry127, factors127, ?_⟩
  rw [linked_checked, shell127_checked]
  convert shell127_accepted using 1 <;> decide +kernel

theorem range15 : CheckedRange model limits Polya.Shell.D10.segments 120 128 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified120) (CheckedRange.one verified121)) (CheckedRange.join (CheckedRange.one verified122) (CheckedRange.one verified123))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified124) (CheckedRange.one verified125)) (CheckedRange.join (CheckedRange.one verified126) (CheckedRange.one verified127))))

end Polya.Bernstein.D10
