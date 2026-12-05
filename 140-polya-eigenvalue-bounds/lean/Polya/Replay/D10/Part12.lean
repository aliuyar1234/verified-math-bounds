import Polya.Bernstein.D10.Part12
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified96 : Accepted model limits Polya.Shell.D10.segments 96 := by
  refine ⟨geometry96, factors96, ?_⟩
  rw [linked_checked, shell96_checked]
  convert shell96_accepted using 1 <;> decide +kernel

private theorem verified97 : Accepted model limits Polya.Shell.D10.segments 97 := by
  refine ⟨geometry97, factors97, ?_⟩
  rw [linked_checked, shell97_checked]
  convert shell97_accepted using 1 <;> decide +kernel

private theorem verified98 : Accepted model limits Polya.Shell.D10.segments 98 := by
  refine ⟨geometry98, factors98, ?_⟩
  rw [linked_checked, shell98_checked]
  convert shell98_accepted using 1 <;> decide +kernel

private theorem verified99 : Accepted model limits Polya.Shell.D10.segments 99 := by
  refine ⟨geometry99, factors99, ?_⟩
  rw [linked_checked, shell99_checked]
  convert shell99_accepted using 1 <;> decide +kernel

private theorem verified100 : Accepted model limits Polya.Shell.D10.segments 100 := by
  refine ⟨geometry100, factors100, ?_⟩
  rw [linked_checked, shell100_checked]
  convert shell100_accepted using 1 <;> decide +kernel

private theorem verified101 : Accepted model limits Polya.Shell.D10.segments 101 := by
  refine ⟨geometry101, factors101, ?_⟩
  rw [linked_checked, shell101_checked]
  convert shell101_accepted using 1 <;> decide +kernel

private theorem verified102 : Accepted model limits Polya.Shell.D10.segments 102 := by
  refine ⟨geometry102, factors102, ?_⟩
  rw [linked_checked, shell102_checked]
  convert shell102_accepted using 1 <;> decide +kernel

private theorem verified103 : Accepted model limits Polya.Shell.D10.segments 103 := by
  refine ⟨geometry103, factors103, ?_⟩
  rw [linked_checked, shell103_checked]
  convert shell103_accepted using 1 <;> decide +kernel

theorem range12 : CheckedRange model limits Polya.Shell.D10.segments 96 104 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified96) (CheckedRange.one verified97)) (CheckedRange.join (CheckedRange.one verified98) (CheckedRange.one verified99))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified100) (CheckedRange.one verified101)) (CheckedRange.join (CheckedRange.one verified102) (CheckedRange.one verified103))))

end Polya.Bernstein.D10
