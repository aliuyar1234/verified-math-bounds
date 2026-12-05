import Polya.Bernstein.D10.Part16
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified128 : Accepted model limits Polya.Shell.D10.segments 128 := by
  refine ⟨geometry128, factors128, ?_⟩
  rw [linked_checked, shell128_checked]
  convert shell128_accepted using 1 <;> decide +kernel

private theorem verified129 : Accepted model limits Polya.Shell.D10.segments 129 := by
  refine ⟨geometry129, factors129, ?_⟩
  rw [linked_checked, shell129_checked]
  convert shell129_accepted using 1 <;> decide +kernel

private theorem verified130 : Accepted model limits Polya.Shell.D10.segments 130 := by
  refine ⟨geometry130, factors130, ?_⟩
  rw [linked_checked, shell130_checked]
  convert shell130_accepted using 1 <;> decide +kernel

private theorem verified131 : Accepted model limits Polya.Shell.D10.segments 131 := by
  refine ⟨geometry131, factors131, ?_⟩
  rw [linked_checked, shell131_checked]
  convert shell131_accepted using 1 <;> decide +kernel

private theorem verified132 : Accepted model limits Polya.Shell.D10.segments 132 := by
  refine ⟨geometry132, factors132, ?_⟩
  rw [linked_checked, shell132_checked]
  convert shell132_accepted using 1 <;> decide +kernel

private theorem verified133 : Accepted model limits Polya.Shell.D10.segments 133 := by
  refine ⟨geometry133, factors133, ?_⟩
  rw [linked_checked, shell133_checked]
  convert shell133_accepted using 1 <;> decide +kernel

private theorem verified134 : Accepted model limits Polya.Shell.D10.segments 134 := by
  refine ⟨geometry134, factors134, ?_⟩
  rw [linked_checked, shell134_checked]
  convert shell134_accepted using 1 <;> decide +kernel

private theorem verified135 : Accepted model limits Polya.Shell.D10.segments 135 := by
  refine ⟨geometry135, factors135, ?_⟩
  rw [linked_checked, shell135_checked]
  convert shell135_accepted using 1 <;> decide +kernel

theorem range16 : CheckedRange model limits Polya.Shell.D10.segments 128 136 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified128) (CheckedRange.one verified129)) (CheckedRange.join (CheckedRange.one verified130) (CheckedRange.one verified131))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified132) (CheckedRange.one verified133)) (CheckedRange.join (CheckedRange.one verified134) (CheckedRange.one verified135))))

end Polya.Bernstein.D10
