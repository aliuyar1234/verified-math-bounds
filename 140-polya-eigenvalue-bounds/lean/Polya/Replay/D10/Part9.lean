import Polya.Bernstein.D10.Part9
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified72 : Accepted model limits Polya.Shell.D10.segments 72 := by
  refine ⟨geometry72, factors72, ?_⟩
  rw [linked_checked, shell72_checked]
  convert shell72_accepted using 1 <;> decide +kernel

private theorem verified73 : Accepted model limits Polya.Shell.D10.segments 73 := by
  refine ⟨geometry73, factors73, ?_⟩
  rw [linked_checked, shell73_checked]
  convert shell73_accepted using 1 <;> decide +kernel

private theorem verified74 : Accepted model limits Polya.Shell.D10.segments 74 := by
  refine ⟨geometry74, factors74, ?_⟩
  rw [linked_checked, shell74_checked]
  convert shell74_accepted using 1 <;> decide +kernel

private theorem verified75 : Accepted model limits Polya.Shell.D10.segments 75 := by
  refine ⟨geometry75, factors75, ?_⟩
  rw [linked_checked, shell75_checked]
  convert shell75_accepted using 1 <;> decide +kernel

private theorem verified76 : Accepted model limits Polya.Shell.D10.segments 76 := by
  refine ⟨geometry76, factors76, ?_⟩
  rw [linked_checked, shell76_checked]
  convert shell76_accepted using 1 <;> decide +kernel

private theorem verified77 : Accepted model limits Polya.Shell.D10.segments 77 := by
  refine ⟨geometry77, factors77, ?_⟩
  rw [linked_checked, shell77_checked]
  convert shell77_accepted using 1 <;> decide +kernel

private theorem verified78 : Accepted model limits Polya.Shell.D10.segments 78 := by
  refine ⟨geometry78, factors78, ?_⟩
  rw [linked_checked, shell78_checked]
  convert shell78_accepted using 1 <;> decide +kernel

private theorem verified79 : Accepted model limits Polya.Shell.D10.segments 79 := by
  refine ⟨geometry79, factors79, ?_⟩
  rw [linked_checked, shell79_checked]
  convert shell79_accepted using 1 <;> decide +kernel

theorem range9 : CheckedRange model limits Polya.Shell.D10.segments 72 80 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified72) (CheckedRange.one verified73)) (CheckedRange.join (CheckedRange.one verified74) (CheckedRange.one verified75))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified76) (CheckedRange.one verified77)) (CheckedRange.join (CheckedRange.one verified78) (CheckedRange.one verified79))))

end Polya.Bernstein.D10
