import Polya.Bernstein.D10.Part21
import Polya.ReplayResult
import Polya.Shell.D10

namespace Polya.Bernstein.D10
open Polya.GramReplay

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem verified168 : Accepted model limits Polya.Shell.D10.segments 168 := by
  refine ⟨geometry168, factors168, ?_⟩
  rw [linked_checked, shell168_checked]
  convert shell168_accepted using 1 <;> decide +kernel

private theorem verified169 : Accepted model limits Polya.Shell.D10.segments 169 := by
  refine ⟨geometry169, factors169, ?_⟩
  rw [linked_checked, shell169_checked]
  convert shell169_accepted using 1 <;> decide +kernel

private theorem verified170 : Accepted model limits Polya.Shell.D10.segments 170 := by
  refine ⟨geometry170, factors170, ?_⟩
  rw [linked_checked, shell170_checked]
  convert shell170_accepted using 1 <;> decide +kernel

private theorem verified171 : Accepted model limits Polya.Shell.D10.segments 171 := by
  refine ⟨geometry171, factors171, ?_⟩
  rw [linked_checked, shell171_checked]
  convert shell171_accepted using 1 <;> decide +kernel

private theorem verified172 : Accepted model limits Polya.Shell.D10.segments 172 := by
  refine ⟨geometry172, factors172, ?_⟩
  rw [linked_checked, shell172_checked]
  convert shell172_accepted using 1 <;> decide +kernel

private theorem verified173 : Accepted model limits Polya.Shell.D10.segments 173 := by
  refine ⟨geometry173, factors173, ?_⟩
  rw [linked_checked, shell173_checked]
  convert shell173_accepted using 1 <;> decide +kernel

private theorem verified174 : Accepted model limits Polya.Shell.D10.segments 174 := by
  refine ⟨geometry174, factors174, ?_⟩
  rw [linked_checked, shell174_checked]
  convert shell174_accepted using 1 <;> decide +kernel

private theorem verified175 : Accepted model limits Polya.Shell.D10.segments 175 := by
  refine ⟨geometry175, factors175, ?_⟩
  rw [linked_checked, shell175_checked]
  convert shell175_accepted using 1 <;> decide +kernel

theorem range21 : CheckedRange model limits Polya.Shell.D10.segments 168 176 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.one verified168) (CheckedRange.one verified169)) (CheckedRange.join (CheckedRange.one verified170) (CheckedRange.one verified171))) (CheckedRange.join (CheckedRange.join (CheckedRange.one verified172) (CheckedRange.one verified173)) (CheckedRange.join (CheckedRange.one verified174) (CheckedRange.one verified175))))

end Polya.Bernstein.D10
