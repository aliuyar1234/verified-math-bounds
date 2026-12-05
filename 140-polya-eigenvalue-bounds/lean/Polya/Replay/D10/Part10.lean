import Polya.Bernstein.D10.Part10
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified80 : Accepted model limits Polya.Shell.D10.segments 80 := by
  refine ⟨geometry80, factors80, ?_⟩
  rw [linked_checked, shell80_checked]
  convert shell80_accepted using 1 <;> decide +kernel

private theorem verified81 : Accepted model limits Polya.Shell.D10.segments 81 := by
  refine ⟨geometry81, factors81, ?_⟩
  rw [linked_checked, shell81_checked]
  convert shell81_accepted using 1 <;> decide +kernel

private theorem verified82 : Accepted model limits Polya.Shell.D10.segments 82 := by
  refine ⟨geometry82, factors82, ?_⟩
  rw [linked_checked, shell82_checked]
  convert shell82_accepted using 1 <;> decide +kernel

private theorem verified83 : Accepted model limits Polya.Shell.D10.segments 83 := by
  refine ⟨geometry83, factors83, ?_⟩
  rw [linked_checked, shell83_checked]
  convert shell83_accepted using 1 <;> decide +kernel

private theorem verified84 : Accepted model limits Polya.Shell.D10.segments 84 := by
  refine ⟨geometry84, factors84, ?_⟩
  rw [linked_checked, shell84_checked]
  convert shell84_accepted using 1 <;> decide +kernel

private theorem verified85 : Accepted model limits Polya.Shell.D10.segments 85 := by
  refine ⟨geometry85, factors85, ?_⟩
  rw [linked_checked, shell85_checked]
  convert shell85_accepted using 1 <;> decide +kernel

private theorem verified86 : Accepted model limits Polya.Shell.D10.segments 86 := by
  refine ⟨geometry86, factors86, ?_⟩
  rw [linked_checked, shell86_checked]
  convert shell86_accepted using 1 <;> decide +kernel

private theorem verified87 : Accepted model limits Polya.Shell.D10.segments 87 := by
  refine ⟨geometry87, factors87, ?_⟩
  rw [linked_checked, shell87_checked]
  convert shell87_accepted using 1 <;> decide +kernel

theorem range10 : CheckedRange model limits Polya.Shell.D10.segments 80 88 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified80) (CheckedRange.one verified81)) (CheckedRange.join (CheckedRange.one verified82) (CheckedRange.one verified83))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified84) (CheckedRange.one verified85)) (CheckedRange.join (CheckedRange.one verified86) (CheckedRange.one verified87))))

end Polya.Bernstein.D10
