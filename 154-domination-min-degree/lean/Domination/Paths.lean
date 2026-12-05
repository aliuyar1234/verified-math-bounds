import Domination.Certificates

namespace Domination

/-- Each block of three uses its middle vertex. The last, shorter block
    uses its last vertex when the usual middle lies past the end. -/
def pathCenters (L : Nat) (hL : 0 < L) : List (Fin L) :=
  ((List.range ((L+2)/3)).map (fun i => (⟨min (3*i+1) (L-1),by omega⟩ : Fin L)))

theorem pathCenters_cover (G : SimpleGraph n) (L : Nat) (hL : 0 < L) (vertex : Fin L → Fin n)
    (edge : ∀ i j : Fin L, j.val = i.val+1 → G.adj (vertex i) (vertex j) = true) :
    let C := (pathCenters L hL).map vertex
    C.length = (L+2)/3 ∧ ∀ j, covers G C (vertex j) = true := by
  constructor
  · simp [pathCenters]
  · intro j
    let i := j.val/3
    let center : Fin L := ⟨min (3*i+1) (L-1),by omega⟩
    have hc : center ∈ pathCenters L hL := List.mem_map.mpr ⟨i,List.mem_range.mpr (by unfold i; omega),rfl⟩
    have hm : vertex center ∈ (pathCenters L hL).map vertex := List.mem_map.mpr ⟨center,hc,rfl⟩
    apply (covers_iff _ _ _).mpr
    have near : center = j ∨ center.val+1 = j.val ∨ j.val+1 = center.val := by
      by_cases h : center.val = j.val
      · exact Or.inl (Fin.ext h)
      · right
        change min (3*(j.val/3)+1) (L-1) ≠ j.val at h
        change min (3*(j.val/3)+1) (L-1)+1 = j.val ∨ j.val+1 = min (3*(j.val/3)+1) (L-1)
        omega
    obtain he | he | he := near
    · exact Or.inl (he ▸ hm)
    · exact Or.inr ⟨_,hm,edge center j he.symm⟩
    · exact Or.inr ⟨_,hm,G.symm _ _ ▸ edge j center he.symm⟩

end Domination
