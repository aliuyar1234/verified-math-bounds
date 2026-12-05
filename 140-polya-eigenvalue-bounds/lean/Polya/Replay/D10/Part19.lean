import Polya.Bernstein.D10.Part19
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified152 : Accepted model limits Polya.Shell.D10.segments 152 := by
  refine ⟨geometry152, factors152, ?_⟩
  rw [linked_checked, shell152_checked]
  convert shell152_accepted using 1 <;> decide +kernel

private theorem verified153 : Accepted model limits Polya.Shell.D10.segments 153 := by
  refine ⟨geometry153, factors153, ?_⟩
  rw [linked_checked, shell153_checked]
  convert shell153_accepted using 1 <;> decide +kernel

private theorem verified154 : Accepted model limits Polya.Shell.D10.segments 154 := by
  refine ⟨geometry154, factors154, ?_⟩
  rw [linked_checked, shell154_checked]
  convert shell154_accepted using 1 <;> decide +kernel

private theorem verified155 : Accepted model limits Polya.Shell.D10.segments 155 := by
  refine ⟨geometry155, factors155, ?_⟩
  rw [linked_checked, shell155_checked]
  convert shell155_accepted using 1 <;> decide +kernel

private theorem verified156 : Accepted model limits Polya.Shell.D10.segments 156 := by
  refine ⟨geometry156, factors156, ?_⟩
  rw [linked_checked, shell156_checked]
  convert shell156_accepted using 1 <;> decide +kernel

private theorem verified157 : Accepted model limits Polya.Shell.D10.segments 157 := by
  refine ⟨geometry157, factors157, ?_⟩
  rw [linked_checked, shell157_checked]
  convert shell157_accepted using 1 <;> decide +kernel

private theorem verified158 : Accepted model limits Polya.Shell.D10.segments 158 := by
  refine ⟨geometry158, factors158, ?_⟩
  rw [linked_checked, shell158_checked]
  convert shell158_accepted using 1 <;> decide +kernel

private theorem verified159 : Accepted model limits Polya.Shell.D10.segments 159 := by
  refine ⟨geometry159, factors159, ?_⟩
  rw [linked_checked, shell159_checked]
  convert shell159_accepted using 1 <;> decide +kernel

theorem range19 : CheckedRange model limits Polya.Shell.D10.segments 152 160 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified152) (CheckedRange.one verified153)) (CheckedRange.join (CheckedRange.one verified154) (CheckedRange.one verified155))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified156) (CheckedRange.one verified157)) (CheckedRange.join (CheckedRange.one verified158) (CheckedRange.one verified159))))

end Polya.Bernstein.D10
