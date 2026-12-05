import AmbidextrousSofa.BranchReplay
import AmbidextrousSofa.IntegerChecks

namespace AmbidextrousSofa.IntegerChecks
open Radix

private theorem groupLengths : groups.map List.length=List.replicate 144 64++[50] := by rfl
private theorem groupCount : groups.length=145 := by rfl

private theorem within (k : Fin 9266) : k.val/64 < groups.length := by
  rw [groupCount]
  omega

private theorem slot (k : Fin 9266) : k.val%64 < (groups[k.val/64]'(within k)).length := by
  have hw := within k
  have hh : k.val/64 < (groups.map List.length).length := by simpa using hw
  change k.val%64 < List.length _
  rw [← List.getElem_map (f:=List.length) (h:=hh)]
  simp only [groupLengths] at *
  by_cases hk : k.val/64<144
  · rw [List.getElem_append_left (by simpa using hk),List.getElem_replicate]
    omega
  · have hs : k.val/64=144 := by rw [groupCount] at hw;omega
    simp [hs]
    omega

/-- Each tree query uses its unique position in the full list of checked comparisons. -/
def audited (k : Fin 9266) : Checked rows where
  serial := k.val
  data := (groups[k.val/64]'(within k))[k.val%64]'(slot k)
  passed := List.all_eq_true.mp (List.all_eq_true.mp passed _ (List.getElem_mem (within k)))
    _ (List.getElem_mem (slot k))

def block (grid : Grid) (start count : Nat) (h : start+count ≤ 9266) : List (Update rows) :=
  List.ofFn fun i : Fin count => ⟨grid,audited ⟨start+i.val,by omega⟩⟩

end AmbidextrousSofa.IntegerChecks
