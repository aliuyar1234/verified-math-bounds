import Polya.Bernstein.D10.Part13
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified104 : Accepted model limits Polya.Shell.D10.segments 104 := by
  refine ⟨geometry104, factors104, ?_⟩
  rw [linked_checked, shell104_checked]
  convert shell104_accepted using 1 <;> decide +kernel

private theorem verified105 : Accepted model limits Polya.Shell.D10.segments 105 := by
  refine ⟨geometry105, factors105, ?_⟩
  rw [linked_checked, shell105_checked]
  convert shell105_accepted using 1 <;> decide +kernel

private theorem verified106 : Accepted model limits Polya.Shell.D10.segments 106 := by
  refine ⟨geometry106, factors106, ?_⟩
  rw [linked_checked, shell106_checked]
  convert shell106_accepted using 1 <;> decide +kernel

private theorem verified107 : Accepted model limits Polya.Shell.D10.segments 107 := by
  refine ⟨geometry107, factors107, ?_⟩
  rw [linked_checked, shell107_checked]
  convert shell107_accepted using 1 <;> decide +kernel

private theorem verified108 : Accepted model limits Polya.Shell.D10.segments 108 := by
  refine ⟨geometry108, factors108, ?_⟩
  rw [linked_checked, shell108_checked]
  convert shell108_accepted using 1 <;> decide +kernel

private theorem verified109 : Accepted model limits Polya.Shell.D10.segments 109 := by
  refine ⟨geometry109, factors109, ?_⟩
  rw [linked_checked, shell109_checked]
  convert shell109_accepted using 1 <;> decide +kernel

private theorem verified110 : Accepted model limits Polya.Shell.D10.segments 110 := by
  refine ⟨geometry110, factors110, ?_⟩
  rw [linked_checked, shell110_checked]
  convert shell110_accepted using 1 <;> decide +kernel

private theorem verified111 : Accepted model limits Polya.Shell.D10.segments 111 := by
  refine ⟨geometry111, factors111, ?_⟩
  rw [linked_checked, shell111_checked]
  convert shell111_accepted using 1 <;> decide +kernel

theorem range13 : CheckedRange model limits Polya.Shell.D10.segments 104 112 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified104) (CheckedRange.one verified105)) (CheckedRange.join (CheckedRange.one verified106) (CheckedRange.one verified107))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified108) (CheckedRange.one verified109)) (CheckedRange.join (CheckedRange.one verified110) (CheckedRange.one verified111))))

end Polya.Bernstein.D10
