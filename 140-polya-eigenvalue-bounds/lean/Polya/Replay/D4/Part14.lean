import Polya.Bernstein.D4.Part14
import Polya.ReplayResult
import Polya.Shell.D4

namespace Polya.Bernstein.D4
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified112 : Accepted model limits Polya.Shell.D4.segments 112 := by
  refine ⟨geometry112, factors112, ?_⟩
  rw [linked_checked, shell112_checked]
  convert shell112_accepted using 1 <;> decide +kernel

private theorem verified113 : Accepted model limits Polya.Shell.D4.segments 113 := by
  refine ⟨geometry113, factors113, ?_⟩
  rw [linked_checked, shell113_checked]
  convert shell113_accepted using 1 <;> decide +kernel

private theorem verified114 : Accepted model limits Polya.Shell.D4.segments 114 := by
  refine ⟨geometry114, factors114, ?_⟩
  rw [linked_checked, shell114_checked]
  convert shell114_accepted using 1 <;> decide +kernel

private theorem verified115 : Accepted model limits Polya.Shell.D4.segments 115 := by
  refine ⟨geometry115, factors115, ?_⟩
  rw [linked_checked, shell115_checked]
  convert shell115_accepted using 1 <;> decide +kernel

private theorem verified116 : Accepted model limits Polya.Shell.D4.segments 116 := by
  refine ⟨geometry116, factors116, ?_⟩
  rw [linked_checked, shell116_checked]
  convert shell116_accepted using 1 <;> decide +kernel

private theorem verified117 : Accepted model limits Polya.Shell.D4.segments 117 := by
  refine ⟨geometry117, factors117, ?_⟩
  rw [linked_checked, shell117_checked]
  convert shell117_accepted using 1 <;> decide +kernel

private theorem verified118 : Accepted model limits Polya.Shell.D4.segments 118 := by
  refine ⟨geometry118, factors118, ?_⟩
  rw [linked_checked, shell118_checked]
  convert shell118_accepted using 1 <;> decide +kernel

theorem range14 : CheckedRange model limits Polya.Shell.D4.segments 112 119 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.one verified112) (CheckedRange.join (CheckedRange.one verified113) (CheckedRange.one verified114))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified115) (CheckedRange.one verified116)) (CheckedRange.join (CheckedRange.one verified117) (CheckedRange.one verified118))))

end Polya.Bernstein.D4
