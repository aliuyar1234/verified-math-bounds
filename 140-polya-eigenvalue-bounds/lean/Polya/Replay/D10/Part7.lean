import Polya.Bernstein.D10.Part7
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified56 : Accepted model limits Polya.Shell.D10.segments 56 := by
  refine ⟨geometry56, factors56, ?_⟩
  rw [linked_checked, shell56_checked]
  convert shell56_accepted using 1 <;> decide +kernel

private theorem verified57 : Accepted model limits Polya.Shell.D10.segments 57 := by
  refine ⟨geometry57, factors57, ?_⟩
  rw [linked_checked, shell57_checked]
  convert shell57_accepted using 1 <;> decide +kernel

private theorem verified58 : Accepted model limits Polya.Shell.D10.segments 58 := by
  refine ⟨geometry58, factors58, ?_⟩
  rw [linked_checked, shell58_checked]
  convert shell58_accepted using 1 <;> decide +kernel

private theorem verified59 : Accepted model limits Polya.Shell.D10.segments 59 := by
  refine ⟨geometry59, factors59, ?_⟩
  rw [linked_checked, shell59_checked]
  convert shell59_accepted using 1 <;> decide +kernel

private theorem verified60 : Accepted model limits Polya.Shell.D10.segments 60 := by
  refine ⟨geometry60, factors60, ?_⟩
  rw [linked_checked, shell60_checked]
  convert shell60_accepted using 1 <;> decide +kernel

private theorem verified61 : Accepted model limits Polya.Shell.D10.segments 61 := by
  refine ⟨geometry61, factors61, ?_⟩
  rw [linked_checked, shell61_checked]
  convert shell61_accepted using 1 <;> decide +kernel

private theorem verified62 : Accepted model limits Polya.Shell.D10.segments 62 := by
  refine ⟨geometry62, factors62, ?_⟩
  rw [linked_checked, shell62_checked]
  convert shell62_accepted using 1 <;> decide +kernel

private theorem verified63 : Accepted model limits Polya.Shell.D10.segments 63 := by
  refine ⟨geometry63, factors63, ?_⟩
  rw [linked_checked, shell63_checked]
  convert shell63_accepted using 1 <;> decide +kernel

theorem range7 : CheckedRange model limits Polya.Shell.D10.segments 56 64 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified56) (CheckedRange.one verified57)) (CheckedRange.join (CheckedRange.one verified58) (CheckedRange.one verified59))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified60) (CheckedRange.one verified61)) (CheckedRange.join (CheckedRange.one verified62) (CheckedRange.one verified63))))

end Polya.Bernstein.D10
