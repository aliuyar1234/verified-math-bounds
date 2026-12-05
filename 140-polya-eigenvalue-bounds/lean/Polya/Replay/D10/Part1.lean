import Polya.Bernstein.D10.Part1
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified8 : Accepted model limits Polya.Shell.D10.segments 8 := by
  refine ⟨geometry8, factors8, ?_⟩
  rw [linked_checked, shell8_checked]
  convert shell8_accepted using 1 <;> decide +kernel

private theorem verified9 : Accepted model limits Polya.Shell.D10.segments 9 := by
  refine ⟨geometry9, factors9, ?_⟩
  rw [linked_checked, shell9_checked]
  convert shell9_accepted using 1 <;> decide +kernel

private theorem verified10 : Accepted model limits Polya.Shell.D10.segments 10 := by
  refine ⟨geometry10, factors10, ?_⟩
  rw [linked_checked, shell10_checked]
  convert shell10_accepted using 1 <;> decide +kernel

private theorem verified11 : Accepted model limits Polya.Shell.D10.segments 11 := by
  refine ⟨geometry11, factors11, ?_⟩
  rw [linked_checked, shell11_checked]
  convert shell11_accepted using 1 <;> decide +kernel

private theorem verified12 : Accepted model limits Polya.Shell.D10.segments 12 := by
  refine ⟨geometry12, factors12, ?_⟩
  rw [linked_checked, shell12_checked]
  convert shell12_accepted using 1 <;> decide +kernel

private theorem verified13 : Accepted model limits Polya.Shell.D10.segments 13 := by
  refine ⟨geometry13, factors13, ?_⟩
  rw [linked_checked, shell13_checked]
  convert shell13_accepted using 1 <;> decide +kernel

private theorem verified14 : Accepted model limits Polya.Shell.D10.segments 14 := by
  refine ⟨geometry14, factors14, ?_⟩
  rw [linked_checked, shell14_checked]
  convert shell14_accepted using 1 <;> decide +kernel

private theorem verified15 : Accepted model limits Polya.Shell.D10.segments 15 := by
  refine ⟨geometry15, factors15, ?_⟩
  rw [linked_checked, shell15_checked]
  convert shell15_accepted using 1 <;> decide +kernel

theorem range1 : CheckedRange model limits Polya.Shell.D10.segments 8 16 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified8) (CheckedRange.one verified9)) (CheckedRange.join (CheckedRange.one verified10) (CheckedRange.one verified11))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified12) (CheckedRange.one verified13)) (CheckedRange.join (CheckedRange.one verified14) (CheckedRange.one verified15))))

end Polya.Bernstein.D10
