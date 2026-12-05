import Polya.Bernstein.D10.Part4
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified32 : Accepted model limits Polya.Shell.D10.segments 32 := by
  refine ⟨geometry32, factors32, ?_⟩
  rw [linked_checked, shell32_checked]
  convert shell32_accepted using 1 <;> decide +kernel

private theorem verified33 : Accepted model limits Polya.Shell.D10.segments 33 := by
  refine ⟨geometry33, factors33, ?_⟩
  rw [linked_checked, shell33_checked]
  convert shell33_accepted using 1 <;> decide +kernel

private theorem verified34 : Accepted model limits Polya.Shell.D10.segments 34 := by
  refine ⟨geometry34, factors34, ?_⟩
  rw [linked_checked, shell34_checked]
  convert shell34_accepted using 1 <;> decide +kernel

private theorem verified35 : Accepted model limits Polya.Shell.D10.segments 35 := by
  refine ⟨geometry35, factors35, ?_⟩
  rw [linked_checked, shell35_checked]
  convert shell35_accepted using 1 <;> decide +kernel

private theorem verified36 : Accepted model limits Polya.Shell.D10.segments 36 := by
  refine ⟨geometry36, factors36, ?_⟩
  rw [linked_checked, shell36_checked]
  convert shell36_accepted using 1 <;> decide +kernel

private theorem verified37 : Accepted model limits Polya.Shell.D10.segments 37 := by
  refine ⟨geometry37, factors37, ?_⟩
  rw [linked_checked, shell37_checked]
  convert shell37_accepted using 1 <;> decide +kernel

private theorem verified38 : Accepted model limits Polya.Shell.D10.segments 38 := by
  refine ⟨geometry38, factors38, ?_⟩
  rw [linked_checked, shell38_checked]
  convert shell38_accepted using 1 <;> decide +kernel

private theorem verified39 : Accepted model limits Polya.Shell.D10.segments 39 := by
  refine ⟨geometry39, factors39, ?_⟩
  rw [linked_checked, shell39_checked]
  convert shell39_accepted using 1 <;> decide +kernel

theorem range4 : CheckedRange model limits Polya.Shell.D10.segments 32 40 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified32) (CheckedRange.one verified33)) (CheckedRange.join (CheckedRange.one verified34) (CheckedRange.one verified35))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified36) (CheckedRange.one verified37)) (CheckedRange.join (CheckedRange.one verified38) (CheckedRange.one verified39))))

end Polya.Bernstein.D10
