import Polya.Bernstein.D10.Part0
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified0 : Accepted model limits Polya.Shell.D10.segments 0 := by
  refine ⟨geometry0, factors0, ?_⟩
  rw [linked_checked, shell0_checked]
  convert shell0_accepted using 1 <;> decide +kernel

private theorem verified1 : Accepted model limits Polya.Shell.D10.segments 1 := by
  refine ⟨geometry1, factors1, ?_⟩
  rw [linked_checked, shell1_checked]
  convert shell1_accepted using 1 <;> decide +kernel

private theorem verified2 : Accepted model limits Polya.Shell.D10.segments 2 := by
  refine ⟨geometry2, factors2, ?_⟩
  rw [linked_checked, shell2_checked]
  convert shell2_accepted using 1 <;> decide +kernel

private theorem verified3 : Accepted model limits Polya.Shell.D10.segments 3 := by
  refine ⟨geometry3, factors3, ?_⟩
  rw [linked_checked, shell3_checked]
  convert shell3_accepted using 1 <;> decide +kernel

private theorem verified4 : Accepted model limits Polya.Shell.D10.segments 4 := by
  refine ⟨geometry4, factors4, ?_⟩
  rw [linked_checked, shell4_checked]
  convert shell4_accepted using 1 <;> decide +kernel

private theorem verified5 : Accepted model limits Polya.Shell.D10.segments 5 := by
  refine ⟨geometry5, factors5, ?_⟩
  rw [linked_checked, shell5_checked]
  convert shell5_accepted using 1 <;> decide +kernel

private theorem verified6 : Accepted model limits Polya.Shell.D10.segments 6 := by
  refine ⟨geometry6, factors6, ?_⟩
  rw [linked_checked, shell6_checked]
  convert shell6_accepted using 1 <;> decide +kernel

private theorem verified7 : Accepted model limits Polya.Shell.D10.segments 7 := by
  refine ⟨geometry7, factors7, ?_⟩
  rw [linked_checked, shell7_checked]
  convert shell7_accepted using 1 <;> decide +kernel

theorem range0 : CheckedRange model limits Polya.Shell.D10.segments 0 8 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified0) (CheckedRange.one verified1)) (CheckedRange.join (CheckedRange.one verified2) (CheckedRange.one verified3))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified4) (CheckedRange.one verified5)) (CheckedRange.join (CheckedRange.one verified6) (CheckedRange.one verified7))))

end Polya.Bernstein.D10
