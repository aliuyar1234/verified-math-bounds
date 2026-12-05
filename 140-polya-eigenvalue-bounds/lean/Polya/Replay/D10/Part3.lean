import Polya.Bernstein.D10.Part3
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified24 : Accepted model limits Polya.Shell.D10.segments 24 := by
  refine ⟨geometry24, factors24, ?_⟩
  rw [linked_checked, shell24_checked]
  convert shell24_accepted using 1 <;> decide +kernel

private theorem verified25 : Accepted model limits Polya.Shell.D10.segments 25 := by
  refine ⟨geometry25, factors25, ?_⟩
  rw [linked_checked, shell25_checked]
  convert shell25_accepted using 1 <;> decide +kernel

private theorem verified26 : Accepted model limits Polya.Shell.D10.segments 26 := by
  refine ⟨geometry26, factors26, ?_⟩
  rw [linked_checked, shell26_checked]
  convert shell26_accepted using 1 <;> decide +kernel

private theorem verified27 : Accepted model limits Polya.Shell.D10.segments 27 := by
  refine ⟨geometry27, factors27, ?_⟩
  rw [linked_checked, shell27_checked]
  convert shell27_accepted using 1 <;> decide +kernel

private theorem verified28 : Accepted model limits Polya.Shell.D10.segments 28 := by
  refine ⟨geometry28, factors28, ?_⟩
  rw [linked_checked, shell28_checked]
  convert shell28_accepted using 1 <;> decide +kernel

private theorem verified29 : Accepted model limits Polya.Shell.D10.segments 29 := by
  refine ⟨geometry29, factors29, ?_⟩
  rw [linked_checked, shell29_checked]
  convert shell29_accepted using 1 <;> decide +kernel

private theorem verified30 : Accepted model limits Polya.Shell.D10.segments 30 := by
  refine ⟨geometry30, factors30, ?_⟩
  rw [linked_checked, shell30_checked]
  convert shell30_accepted using 1 <;> decide +kernel

private theorem verified31 : Accepted model limits Polya.Shell.D10.segments 31 := by
  refine ⟨geometry31, factors31, ?_⟩
  rw [linked_checked, shell31_checked]
  convert shell31_accepted using 1 <;> decide +kernel

theorem range3 : CheckedRange model limits Polya.Shell.D10.segments 24 32 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified24) (CheckedRange.one verified25)) (CheckedRange.join (CheckedRange.one verified26) (CheckedRange.one verified27))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified28) (CheckedRange.one verified29)) (CheckedRange.join (CheckedRange.one verified30) (CheckedRange.one verified31))))

end Polya.Bernstein.D10
