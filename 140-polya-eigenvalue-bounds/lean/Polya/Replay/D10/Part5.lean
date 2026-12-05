import Polya.Bernstein.D10.Part5
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified40 : Accepted model limits Polya.Shell.D10.segments 40 := by
  refine ⟨geometry40, factors40, ?_⟩
  rw [linked_checked, shell40_checked]
  convert shell40_accepted using 1 <;> decide +kernel

private theorem verified41 : Accepted model limits Polya.Shell.D10.segments 41 := by
  refine ⟨geometry41, factors41, ?_⟩
  rw [linked_checked, shell41_checked]
  convert shell41_accepted using 1 <;> decide +kernel

private theorem verified42 : Accepted model limits Polya.Shell.D10.segments 42 := by
  refine ⟨geometry42, factors42, ?_⟩
  rw [linked_checked, shell42_checked]
  convert shell42_accepted using 1 <;> decide +kernel

private theorem verified43 : Accepted model limits Polya.Shell.D10.segments 43 := by
  refine ⟨geometry43, factors43, ?_⟩
  rw [linked_checked, shell43_checked]
  convert shell43_accepted using 1 <;> decide +kernel

private theorem verified44 : Accepted model limits Polya.Shell.D10.segments 44 := by
  refine ⟨geometry44, factors44, ?_⟩
  rw [linked_checked, shell44_checked]
  convert shell44_accepted using 1 <;> decide +kernel

private theorem verified45 : Accepted model limits Polya.Shell.D10.segments 45 := by
  refine ⟨geometry45, factors45, ?_⟩
  rw [linked_checked, shell45_checked]
  convert shell45_accepted using 1 <;> decide +kernel

private theorem verified46 : Accepted model limits Polya.Shell.D10.segments 46 := by
  refine ⟨geometry46, factors46, ?_⟩
  rw [linked_checked, shell46_checked]
  convert shell46_accepted using 1 <;> decide +kernel

private theorem verified47 : Accepted model limits Polya.Shell.D10.segments 47 := by
  refine ⟨geometry47, factors47, ?_⟩
  rw [linked_checked, shell47_checked]
  convert shell47_accepted using 1 <;> decide +kernel

theorem range5 : CheckedRange model limits Polya.Shell.D10.segments 40 48 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified40) (CheckedRange.one verified41)) (CheckedRange.join (CheckedRange.one verified42) (CheckedRange.one verified43))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified44) (CheckedRange.one verified45)) (CheckedRange.join (CheckedRange.one verified46) (CheckedRange.one verified47))))

end Polya.Bernstein.D10
