import Polya.Bernstein.D10.Part2
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified16 : Accepted model limits Polya.Shell.D10.segments 16 := by
  refine ⟨geometry16, factors16, ?_⟩
  rw [linked_checked, shell16_checked]
  convert shell16_accepted using 1 <;> decide +kernel

private theorem verified17 : Accepted model limits Polya.Shell.D10.segments 17 := by
  refine ⟨geometry17, factors17, ?_⟩
  rw [linked_checked, shell17_checked]
  convert shell17_accepted using 1 <;> decide +kernel

private theorem verified18 : Accepted model limits Polya.Shell.D10.segments 18 := by
  refine ⟨geometry18, factors18, ?_⟩
  rw [linked_checked, shell18_checked]
  convert shell18_accepted using 1 <;> decide +kernel

private theorem verified19 : Accepted model limits Polya.Shell.D10.segments 19 := by
  refine ⟨geometry19, factors19, ?_⟩
  rw [linked_checked, shell19_checked]
  convert shell19_accepted using 1 <;> decide +kernel

private theorem verified20 : Accepted model limits Polya.Shell.D10.segments 20 := by
  refine ⟨geometry20, factors20, ?_⟩
  rw [linked_checked, shell20_checked]
  convert shell20_accepted using 1 <;> decide +kernel

private theorem verified21 : Accepted model limits Polya.Shell.D10.segments 21 := by
  refine ⟨geometry21, factors21, ?_⟩
  rw [linked_checked, shell21_checked]
  convert shell21_accepted using 1 <;> decide +kernel

private theorem verified22 : Accepted model limits Polya.Shell.D10.segments 22 := by
  refine ⟨geometry22, factors22, ?_⟩
  rw [linked_checked, shell22_checked]
  convert shell22_accepted using 1 <;> decide +kernel

private theorem verified23 : Accepted model limits Polya.Shell.D10.segments 23 := by
  refine ⟨geometry23, factors23, ?_⟩
  rw [linked_checked, shell23_checked]
  convert shell23_accepted using 1 <;> decide +kernel

theorem range2 : CheckedRange model limits Polya.Shell.D10.segments 16 24 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified16) (CheckedRange.one verified17)) (CheckedRange.join (CheckedRange.one verified18) (CheckedRange.one verified19))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified20) (CheckedRange.one verified21)) (CheckedRange.join (CheckedRange.one verified22) (CheckedRange.one verified23))))

end Polya.Bernstein.D10
