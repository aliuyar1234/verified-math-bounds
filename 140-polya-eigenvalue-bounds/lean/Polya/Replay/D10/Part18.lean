import Polya.Bernstein.D10.Part18
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified144 : Accepted model limits Polya.Shell.D10.segments 144 := by
  refine ⟨geometry144, factors144, ?_⟩
  rw [linked_checked, shell144_checked]
  convert shell144_accepted using 1 <;> decide +kernel

private theorem verified145 : Accepted model limits Polya.Shell.D10.segments 145 := by
  refine ⟨geometry145, factors145, ?_⟩
  rw [linked_checked, shell145_checked]
  convert shell145_accepted using 1 <;> decide +kernel

private theorem verified146 : Accepted model limits Polya.Shell.D10.segments 146 := by
  refine ⟨geometry146, factors146, ?_⟩
  rw [linked_checked, shell146_checked]
  convert shell146_accepted using 1 <;> decide +kernel

private theorem verified147 : Accepted model limits Polya.Shell.D10.segments 147 := by
  refine ⟨geometry147, factors147, ?_⟩
  rw [linked_checked, shell147_checked]
  convert shell147_accepted using 1 <;> decide +kernel

private theorem verified148 : Accepted model limits Polya.Shell.D10.segments 148 := by
  refine ⟨geometry148, factors148, ?_⟩
  rw [linked_checked, shell148_checked]
  convert shell148_accepted using 1 <;> decide +kernel

private theorem verified149 : Accepted model limits Polya.Shell.D10.segments 149 := by
  refine ⟨geometry149, factors149, ?_⟩
  rw [linked_checked, shell149_checked]
  convert shell149_accepted using 1 <;> decide +kernel

private theorem verified150 : Accepted model limits Polya.Shell.D10.segments 150 := by
  refine ⟨geometry150, factors150, ?_⟩
  rw [linked_checked, shell150_checked]
  convert shell150_accepted using 1 <;> decide +kernel

private theorem verified151 : Accepted model limits Polya.Shell.D10.segments 151 := by
  refine ⟨geometry151, factors151, ?_⟩
  rw [linked_checked, shell151_checked]
  convert shell151_accepted using 1 <;> decide +kernel

theorem range18 : CheckedRange model limits Polya.Shell.D10.segments 144 152 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified144) (CheckedRange.one verified145)) (CheckedRange.join (CheckedRange.one verified146) (CheckedRange.one verified147))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified148) (CheckedRange.one verified149)) (CheckedRange.join (CheckedRange.one verified150) (CheckedRange.one verified151))))

end Polya.Bernstein.D10
