import AcyclicIndex.Enumeration
import AcyclicIndex.LastWrite

namespace AcyclicIndex

@[simp] theorem circuit_length (vs : List Nat) : (circuit vs).length = vs.length := by
  cases vs with
  | nil => rfl
  | cons u us => simp [circuit]

@[simp] theorem cycle_ids_length (g : Graph) (vs : List Nat) : (g.ids vs).length = vs.length := by
  simp [Graph.ids]

namespace LastWrite
theorem unique_anchored_octagons (xs : List Nat) (len : xs.length = 5)
    (h : graph.CanonicalListing 0 1 (2::xs)) :
    graph.ids (0::1::2::xs) = T ∨ graph.ids (0::1::2::xs) = D := by
  have hc := graph.enumeration_complete 0 1 (2::xs) h
  let c := graph.ids (0::1::2::xs)
  have length_c : c.length = 8 := by simp [c,len]
  have first : c.contains 0 = true := by change (0::1::_).contains 0 = true; rfl
  have second : c.contains 1 = true := by change (0::1::_).contains 1 = true; rfl
  have hh : c ∈ graph.cycles.filter (fun w => w.length == 8 && w.contains 0 && w.contains 1) :=
    List.mem_filter.mpr ⟨hc,by simp only [length_c,first,second]; rfl⟩
  rw [octagons] at hh
  simpa using hh
end LastWrite
end AcyclicIndex
