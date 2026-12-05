import Polya.Bernstein.D10.Part20
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified160 : Accepted model limits Polya.Shell.D10.segments 160 := by
  refine ⟨geometry160, factors160, ?_⟩
  rw [linked_checked, shell160_checked]
  convert shell160_accepted using 1 <;> decide +kernel

private theorem verified161 : Accepted model limits Polya.Shell.D10.segments 161 := by
  refine ⟨geometry161, factors161, ?_⟩
  rw [linked_checked, shell161_checked]
  convert shell161_accepted using 1 <;> decide +kernel

private theorem verified162 : Accepted model limits Polya.Shell.D10.segments 162 := by
  refine ⟨geometry162, factors162, ?_⟩
  rw [linked_checked, shell162_checked]
  convert shell162_accepted using 1 <;> decide +kernel

private theorem verified163 : Accepted model limits Polya.Shell.D10.segments 163 := by
  refine ⟨geometry163, factors163, ?_⟩
  rw [linked_checked, shell163_checked]
  convert shell163_accepted using 1 <;> decide +kernel

private theorem verified164 : Accepted model limits Polya.Shell.D10.segments 164 := by
  refine ⟨geometry164, factors164, ?_⟩
  rw [linked_checked, shell164_checked]
  convert shell164_accepted using 1 <;> decide +kernel

private theorem verified165 : Accepted model limits Polya.Shell.D10.segments 165 := by
  refine ⟨geometry165, factors165, ?_⟩
  rw [linked_checked, shell165_checked]
  convert shell165_accepted using 1 <;> decide +kernel

private theorem verified166 : Accepted model limits Polya.Shell.D10.segments 166 := by
  refine ⟨geometry166, factors166, ?_⟩
  rw [linked_checked, shell166_checked]
  convert shell166_accepted using 1 <;> decide +kernel

private theorem verified167 : Accepted model limits Polya.Shell.D10.segments 167 := by
  refine ⟨geometry167, factors167, ?_⟩
  rw [linked_checked, shell167_checked]
  convert shell167_accepted using 1 <;> decide +kernel

theorem range20 : CheckedRange model limits Polya.Shell.D10.segments 160 168 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified160) (CheckedRange.one verified161)) (CheckedRange.join (CheckedRange.one verified162) (CheckedRange.one verified163))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified164) (CheckedRange.one verified165)) (CheckedRange.join (CheckedRange.one verified166) (CheckedRange.one verified167))))

end Polya.Bernstein.D10
