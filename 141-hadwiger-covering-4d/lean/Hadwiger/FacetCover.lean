import Hadwiger.Assembly
import Hadwiger.Contacts

open Set

namespace Hadwiger

theorem covered_unless_exceptional {K : Set Point} (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {ι : Type*} (u : ι → Point) {d : ℝ}
    (sk : ∀ x, SkeletonAt d x → ∃ a, x ∈ light K (u a))
    {c : Point} (cf : c ∈ Cube d) (i : Fin 4) (side : OnSide d (c i))
    (h : ¬ (Sharp K c i ∧ RelSide d c i)) : ∃ a, c ∈ light K (u a) := by
  by_contra! miss
  apply h
  constructor
  · apply sharp_of_missed_contact hc hi u cf _ miss
    rintro y hy hyi ⟨j,hji,hj⟩
    exact sk y ⟨hy,i,j,Ne.symm hji,hyi ▸ side,hj⟩
  · intro j hji
    have no : ¬ OnSide d (c j) := by
      intro hj
      obtain ⟨a,ha⟩ := sk c ⟨cf,i,j,Ne.symm hji,side,hj⟩
      exact miss a ha
    exact ⟨lt_of_le_of_ne (cf j).1 (fun e => no (Or.inl e.symm)),
      lt_of_le_of_ne (cf j).2 (fun e => no (Or.inr e))⟩

end Hadwiger
