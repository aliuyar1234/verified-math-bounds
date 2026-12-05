import Polya.Bernstein.D10.Part17
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified136 : Accepted model limits Polya.Shell.D10.segments 136 := by
  refine ⟨geometry136, factors136, ?_⟩
  rw [linked_checked, shell136_checked]
  convert shell136_accepted using 1 <;> decide +kernel

private theorem verified137 : Accepted model limits Polya.Shell.D10.segments 137 := by
  refine ⟨geometry137, factors137, ?_⟩
  rw [linked_checked, shell137_checked]
  convert shell137_accepted using 1 <;> decide +kernel

private theorem verified138 : Accepted model limits Polya.Shell.D10.segments 138 := by
  refine ⟨geometry138, factors138, ?_⟩
  rw [linked_checked, shell138_checked]
  convert shell138_accepted using 1 <;> decide +kernel

private theorem verified139 : Accepted model limits Polya.Shell.D10.segments 139 := by
  refine ⟨geometry139, factors139, ?_⟩
  rw [linked_checked, shell139_checked]
  convert shell139_accepted using 1 <;> decide +kernel

private theorem verified140 : Accepted model limits Polya.Shell.D10.segments 140 := by
  refine ⟨geometry140, factors140, ?_⟩
  rw [linked_checked, shell140_checked]
  convert shell140_accepted using 1 <;> decide +kernel

private theorem verified141 : Accepted model limits Polya.Shell.D10.segments 141 := by
  refine ⟨geometry141, factors141, ?_⟩
  rw [linked_checked, shell141_checked]
  convert shell141_accepted using 1 <;> decide +kernel

private theorem verified142 : Accepted model limits Polya.Shell.D10.segments 142 := by
  refine ⟨geometry142, factors142, ?_⟩
  rw [linked_checked, shell142_checked]
  convert shell142_accepted using 1 <;> decide +kernel

private theorem verified143 : Accepted model limits Polya.Shell.D10.segments 143 := by
  refine ⟨geometry143, factors143, ?_⟩
  rw [linked_checked, shell143_checked]
  convert shell143_accepted using 1 <;> decide +kernel

theorem range17 : CheckedRange model limits Polya.Shell.D10.segments 136 144 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified136) (CheckedRange.one verified137)) (CheckedRange.join (CheckedRange.one verified138) (CheckedRange.one verified139))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified140) (CheckedRange.one verified141)) (CheckedRange.join (CheckedRange.one verified142) (CheckedRange.one verified143))))

end Polya.Bernstein.D10
