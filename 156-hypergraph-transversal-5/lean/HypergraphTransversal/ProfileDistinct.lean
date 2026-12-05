import HypergraphTransversal.Profiles

namespace HypergraphTransversal.Profiles

/-- Prefixing a multiplicity distinguishes the different branches of the enumeration. -/
theorem enumerate_nodup (k L : Nat) (sizes : List Nat) (I A : Nat) :
    (enumerate k L sizes I A).Nodup := by
  induction sizes generalizing I A with
  | nil => by_cases h : I = 0 <;> simp [enumerate,h]
  | cons j js ih =>
    rw [enumerate]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro z _
      exact (ih _ _).map _ (fun _ _ h e => h (List.cons.inj e).2)
    · apply List.nodup_range.imp
      intro a b hab x hx y hy he
      obtain ⟨px,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨py,_,rfl⟩ := List.mem_map.mp hy
      exact hab (Prod.mk.inj (List.cons.inj he).1).2

theorem Row.profiles_nodup (r : Row) : r.profiles.Nodup := enumerate_nodup _ _ _ _ _

end HypergraphTransversal.Profiles
