import Polya.Bernstein.D10.Part11
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified88 : Accepted model limits Polya.Shell.D10.segments 88 := by
  refine ⟨geometry88, factors88, ?_⟩
  rw [linked_checked, shell88_checked]
  convert shell88_accepted using 1 <;> decide +kernel

private theorem verified89 : Accepted model limits Polya.Shell.D10.segments 89 := by
  refine ⟨geometry89, factors89, ?_⟩
  rw [linked_checked, shell89_checked]
  convert shell89_accepted using 1 <;> decide +kernel

private theorem verified90 : Accepted model limits Polya.Shell.D10.segments 90 := by
  refine ⟨geometry90, factors90, ?_⟩
  rw [linked_checked, shell90_checked]
  convert shell90_accepted using 1 <;> decide +kernel

private theorem verified91 : Accepted model limits Polya.Shell.D10.segments 91 := by
  refine ⟨geometry91, factors91, ?_⟩
  rw [linked_checked, shell91_checked]
  convert shell91_accepted using 1 <;> decide +kernel

private theorem verified92 : Accepted model limits Polya.Shell.D10.segments 92 := by
  refine ⟨geometry92, factors92, ?_⟩
  rw [linked_checked, shell92_checked]
  convert shell92_accepted using 1 <;> decide +kernel

private theorem verified93 : Accepted model limits Polya.Shell.D10.segments 93 := by
  refine ⟨geometry93, factors93, ?_⟩
  rw [linked_checked, shell93_checked]
  convert shell93_accepted using 1 <;> decide +kernel

private theorem verified94 : Accepted model limits Polya.Shell.D10.segments 94 := by
  refine ⟨geometry94, factors94, ?_⟩
  rw [linked_checked, shell94_checked]
  convert shell94_accepted using 1 <;> decide +kernel

private theorem verified95 : Accepted model limits Polya.Shell.D10.segments 95 := by
  refine ⟨geometry95, factors95, ?_⟩
  rw [linked_checked, shell95_checked]
  convert shell95_accepted using 1 <;> decide +kernel

theorem range11 : CheckedRange model limits Polya.Shell.D10.segments 88 96 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified88) (CheckedRange.one verified89)) (CheckedRange.join (CheckedRange.one verified90) (CheckedRange.one verified91))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified92) (CheckedRange.one verified93)) (CheckedRange.join (CheckedRange.one verified94) (CheckedRange.one verified95))))

end Polya.Bernstein.D10
