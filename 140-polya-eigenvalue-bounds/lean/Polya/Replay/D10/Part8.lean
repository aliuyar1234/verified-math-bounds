import Polya.Bernstein.D10.Part8
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified64 : Accepted model limits Polya.Shell.D10.segments 64 := by
  refine ⟨geometry64, factors64, ?_⟩
  rw [linked_checked, shell64_checked]
  convert shell64_accepted using 1 <;> decide +kernel

private theorem verified65 : Accepted model limits Polya.Shell.D10.segments 65 := by
  refine ⟨geometry65, factors65, ?_⟩
  rw [linked_checked, shell65_checked]
  convert shell65_accepted using 1 <;> decide +kernel

private theorem verified66 : Accepted model limits Polya.Shell.D10.segments 66 := by
  refine ⟨geometry66, factors66, ?_⟩
  rw [linked_checked, shell66_checked]
  convert shell66_accepted using 1 <;> decide +kernel

private theorem verified67 : Accepted model limits Polya.Shell.D10.segments 67 := by
  refine ⟨geometry67, factors67, ?_⟩
  rw [linked_checked, shell67_checked]
  convert shell67_accepted using 1 <;> decide +kernel

private theorem verified68 : Accepted model limits Polya.Shell.D10.segments 68 := by
  refine ⟨geometry68, factors68, ?_⟩
  rw [linked_checked, shell68_checked]
  convert shell68_accepted using 1 <;> decide +kernel

private theorem verified69 : Accepted model limits Polya.Shell.D10.segments 69 := by
  refine ⟨geometry69, factors69, ?_⟩
  rw [linked_checked, shell69_checked]
  convert shell69_accepted using 1 <;> decide +kernel

private theorem verified70 : Accepted model limits Polya.Shell.D10.segments 70 := by
  refine ⟨geometry70, factors70, ?_⟩
  rw [linked_checked, shell70_checked]
  convert shell70_accepted using 1 <;> decide +kernel

private theorem verified71 : Accepted model limits Polya.Shell.D10.segments 71 := by
  refine ⟨geometry71, factors71, ?_⟩
  rw [linked_checked, shell71_checked]
  convert shell71_accepted using 1 <;> decide +kernel

theorem range8 : CheckedRange model limits Polya.Shell.D10.segments 64 72 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified64) (CheckedRange.one verified65)) (CheckedRange.join (CheckedRange.one verified66) (CheckedRange.one verified67))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified68) (CheckedRange.one verified69)) (CheckedRange.join (CheckedRange.one verified70) (CheckedRange.one verified71))))

end Polya.Bernstein.D10
