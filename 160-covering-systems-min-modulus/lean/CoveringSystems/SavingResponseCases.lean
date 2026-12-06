import CoveringSystems.SavingShape
import CoveringSystems.SavingRows.Responses

namespace CoveringSystems.SavingLedger.RoughStage
open Census.Summary DivisorModel

def shapeTest (s : Sample) (base : List Nat) (cut : Nat) :=
  decide (s.core.length=base.length) && rangeOK (fun j => decide (upTo s.core j=upTo base j)) 0 (cut+1)

theorem shapeTest_sound {s base cut} (test : shapeTest s base cut=true) : SameShape s base cut := by
  obtain ⟨len,counts⟩:=Bool.and_eq_true_iff.mp test
  exact ⟨of_decide_eq_true len,fun i hi => of_decide_eq_true (each counts i (by omega))⟩

end CoveringSystems.SavingLedger.RoughStage

namespace CoveringSystems.SavingLedger.Core
open DivisorModel Census.Summary

def caseTest (u : Nodes) (keys : List Nat) (i : Nat) := (u.response i==0) || keys.contains i

theorem responses_from_cases {ps b bs t u keys}
    (complete : rangeOK (caseTest u keys) 0 t.size=true)
    (bound : ∀ i∈keys,∀ ds,History ps (t.key i) ds → Response b bs ds (u.response i)) :
    Responses ps b bs t u := by
  intro i hi positive
  have found:=(Bool.or_eq_true_iff.mp (each complete i hi)).resolve_left (by simp [Nat.ne_of_gt positive])
  exact bound i (List.contains_iff_mem.mp found)

theorem add_case {P : Nat → Prop} {i : Nat} {xs : List Nat} (first : P i) (rest : ∀ j∈xs,P j) :
    ∀ j∈i::xs,P j := by
  intro j hj; rcases List.mem_cons.mp hj with rfl|inTail
  · exact first
  · exact rest j inTail

end CoveringSystems.SavingLedger.Core
