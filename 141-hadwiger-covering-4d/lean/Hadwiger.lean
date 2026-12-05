import Hadwiger.Bound
import Hadwiger.Orientation
import Hadwiger.FrameConsequences

open Set

/-- Every compact convex body with nonempty interior in four real dimensions
can be illuminated by 92 nonzero directions. -/
theorem hadwiger_four_illumination_le_92 (K : Set (Fin 4 → ℝ)) (compact : IsCompact K)
    (convex : Convex ℝ K) (inside : (interior K).Nonempty) :
    ∃ u : Fin 92 → (Fin 4 → ℝ), (∀ i, u i ≠ 0) ∧ ∀ x ∈ frontier K,
      ∃ i, ∃ t : ℝ, 0 < t ∧ x + t • u i ∈ interior K := by
  obtain ⟨T,⟨p⟩⟩ := Hadwiger.exists_position compact convex inside
  let L := T.toAffineEquiv.linear
  have intEq : T '' interior K = interior (T '' K) := T.toHomeomorph.image_interior K
  obtain ⟨u,hn,h⟩ := Hadwiger.positioned_illumination (compact.image T.continuous)
    (Convex.affine_image T.toAffineEquiv.toAffineMap convex) (intEq ▸ inside.image T) p
  refine ⟨fun i => L.symm (u i), fun i => by simpa using hn i, fun x hx => ?_⟩
  obtain ⟨i,t,ht,hx'⟩ := h (T x) (mem_image_of_mem T (compact.isClosed.frontier_subset hx))
  refine ⟨i,t,ht,?_⟩
  have eq : T (x + t • L.symm (u i)) = T x + t • u i := by
    rw [add_comm x]
    change T.toAffineEquiv ((t • L.symm (u i)) +ᵥ x) = _
    rw [AffineEquiv.map_vadd]
    change L (t • L.symm (u i)) + T x = _
    rw [map_smul,LinearEquiv.apply_symm_apply,add_comm]
  rw [← eq,← intEq] at hx'
  exact T.injective.mem_set_image.mp hx'

/-- The 92 homothets have a single common ratio strictly between zero and one. -/
theorem hadwiger_four_homothet_le_92 (K : Set (Fin 4 → ℝ)) (compact : IsCompact K)
    (convex : Convex ℝ K) (inside : (interior K).Nonempty) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∃ v : Fin 92 → (Fin 4 → ℝ),
      K ⊆ ⋃ i, (fun x => lam • x + v i) '' K := by
  obtain ⟨u,_,h⟩ := hadwiger_four_illumination_le_92 K compact convex inside
  exact Hadwiger.homothet_of_illumination compact convex u h
