import Polya.Bernstein.D10.Part6
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified48 : Accepted model limits Polya.Shell.D10.segments 48 := by
  refine ⟨geometry48, factors48, ?_⟩
  rw [linked_checked, shell48_checked]
  convert shell48_accepted using 1 <;> decide +kernel

private theorem verified49 : Accepted model limits Polya.Shell.D10.segments 49 := by
  refine ⟨geometry49, factors49, ?_⟩
  rw [linked_checked, shell49_checked]
  convert shell49_accepted using 1 <;> decide +kernel

private theorem verified50 : Accepted model limits Polya.Shell.D10.segments 50 := by
  refine ⟨geometry50, factors50, ?_⟩
  rw [linked_checked, shell50_checked]
  convert shell50_accepted using 1 <;> decide +kernel

private theorem verified51 : Accepted model limits Polya.Shell.D10.segments 51 := by
  refine ⟨geometry51, factors51, ?_⟩
  rw [linked_checked, shell51_checked]
  convert shell51_accepted using 1 <;> decide +kernel

private theorem verified52 : Accepted model limits Polya.Shell.D10.segments 52 := by
  refine ⟨geometry52, factors52, ?_⟩
  rw [linked_checked, shell52_checked]
  convert shell52_accepted using 1 <;> decide +kernel

private theorem verified53 : Accepted model limits Polya.Shell.D10.segments 53 := by
  refine ⟨geometry53, factors53, ?_⟩
  rw [linked_checked, shell53_checked]
  convert shell53_accepted using 1 <;> decide +kernel

private theorem verified54 : Accepted model limits Polya.Shell.D10.segments 54 := by
  refine ⟨geometry54, factors54, ?_⟩
  rw [linked_checked, shell54_checked]
  convert shell54_accepted using 1 <;> decide +kernel

private theorem verified55 : Accepted model limits Polya.Shell.D10.segments 55 := by
  refine ⟨geometry55, factors55, ?_⟩
  rw [linked_checked, shell55_checked]
  convert shell55_accepted using 1 <;> decide +kernel

theorem range6 : CheckedRange model limits Polya.Shell.D10.segments 48 56 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified48) (CheckedRange.one verified49)) (CheckedRange.join (CheckedRange.one verified50) (CheckedRange.one verified51))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified52) (CheckedRange.one verified53)) (CheckedRange.join (CheckedRange.one verified54) (CheckedRange.one verified55))))

end Polya.Bernstein.D10
