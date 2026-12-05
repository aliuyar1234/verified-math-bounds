import HypergraphTransversal.MatchingDefs

namespace HypergraphTransversal.Matching

variable {α : Type u} [DecidableEq α]

/-- An edge with two unmatched endpoints can be added to the matching. -/
theorem maximum_covers_edge {E M : List (α × α)} (hm : IsMaximum E M)
    {e : α × α} (he : e ∈ E) (hne : e.1 ≠ e.2) : e.1 ∈ ends M ∨ e.2 ∈ ends M := by
  by_cases ha : e.1 ∈ ends M
  · exact Or.inl ha
  by_cases hb : e.2 ∈ ends M
  · exact Or.inr hb
  have hc : MatchingIn E (e :: M) := by
    refine ⟨List.cons_subset.mpr ⟨he,hm.1.1⟩, ?_⟩
    change (e.1 :: e.2 :: ends M).Nodup
    simp [List.nodup_cons, hne, ha, hb, hm.1.2]
  have h := hm.2 _ hc
  simp only [List.length_cons] at h
  omega

/-- Two distinct free endpoints would replace this matched edge with two edges. -/
theorem maximum_cross_eq {E M : List (α × α)} (hm : IsMaximum E M)
    {m e f : α × α} {x y : α} (hmem : m ∈ M) (he : e ∈ E) (hf : f ∈ E)
    (hex : (e.1 = m.1 ∧ e.2 = x) ∨ (e.1 = x ∧ e.2 = m.1))
    (hfy : (f.1 = m.2 ∧ f.2 = y) ∨ (f.1 = y ∧ f.2 = m.2))
    (hx : x ∉ ends M) (hy : y ∉ ends M) : x = y := by
  by_cases hxy : x = y
  · exact hxy
  let R := M.erase m
  have hperm : List.Perm (ends M) (m.1 :: m.2 :: ends R) :=
    by
      simpa only [ends,R,List.flatMap_cons,List.cons_append,List.nil_append] using
        (List.perm_cons_erase hmem).flatMap_right (fun p : α × α => [p.1, p.2])
  have hnod := hperm.nodup hm.1.2
  have hx' : x ∉ m.1 :: m.2 :: ends R := fun h => hx (hperm.mem_iff.mpr h)
  have hy' : y ∉ m.1 :: m.2 :: ends R := fun h => hy (hperm.mem_iff.mpr h)
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnod hx' hy'
  have hc : MatchingIn E (e :: f :: R) := by
    refine ⟨List.cons_subset.mpr ⟨he,List.cons_subset.mpr ⟨hf, fun _ h => hm.1.1 (List.erase_sublist.subset h)⟩⟩, ?_⟩
    change (e.1 :: e.2 :: f.1 :: f.2 :: ends R).Nodup
    rcases hex with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases hfy with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ <;>
      simp only [h₁,h₂,h₃,h₄,List.nodup_cons,List.mem_cons,not_or] <;> grind
  have h := hm.2 _ hc
  have len := (List.perm_cons_erase hmem).length_eq
  change M.length = R.length + 1 at len
  simp only [List.length_cons] at h
  omega

end HypergraphTransversal.Matching
