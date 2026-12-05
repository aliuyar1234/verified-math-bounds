import Hadwiger.Opposite
import Hadwiger.NormalCone
import Hadwiger.FacetCover

open Matrix Set
open scoped Matrix

namespace Hadwiger

/-- Symmetry of the width polar lets the same extreme frame maximize the
absolute determinant. -/
theorem exists_absolute_width_frame {K : Set Row} (hk : IsCompact K) (hi : (interior K).Nonempty) :
    ∃ M : Frame, 0 < M.det ∧ (∀ i, M i ∈ (widthPolar K).extremePoints ℝ) ∧
      ∀ A : Frame, (∀ i, A i ∈ widthPolar K) → |A.det| ≤ M.det := by
  obtain ⟨M,hm,rows,bound⟩ := exists_extreme_width_frame hk hi
  refine ⟨M,hm,rows,fun A hA => abs_le.mpr ⟨?_,bound A hA⟩⟩
  have negRow : -A 0 ∈ widthPolar K := by
    intro x hx y hy
    rw [neg_dotProduct, ← dotProduct_neg, neg_sub]
    exact hA 0 y hy x hx
  have hu := bound (A.updateRow 0 ((-1 : ℝ) • A 0)) (fun k => by
    by_cases h : k = 0
    · simpa [h] using negRow
    · simpa [updateRow_ne h] using hA k)
  rw [det_updateRow_smul,updateRow_eq_self,neg_one_mul] at hu
  linarith

theorem opposite_facet_normals_not_both_interior {K : Set Row} (box : K ⊆ Cube 1)
    {i : Fin 4} {a : Row} (ha : a ∈ K) (hb : a + Pi.single i 1 ∈ K)
    (ex : Pi.single i 1 ∈ (widthPolar K).extremePoints ℝ) :
    ¬ (facetNormal i false ∈ interior (normalCone K a) ∧
      facetNormal i true ∈ interior (normalCone K (a + Pi.single i 1))) := by
  have ha0 : a i = 0 := by
    have hu := (box hb i).2
    simp at hu
    exact le_antisymm hu (box ha i).1
  have lower (x : Row) (hx : x ∈ K) : a i ≤ x i := ha0 ▸ (box hx i).1
  have upper (x : Row) (hx : x ∈ K) : x i ≤ (a + Pi.single i 1 : Row) i := by
    simpa [ha0] using (box hx i).2
  rintro ⟨hl,hu⟩
  exact opposite_not_both_sharp box ha hb ex ⟨(sharp_iff_interior_facetNormal i false lower).mpr hl,
    (sharp_iff_interior_facetNormal i true upper).mpr hu⟩

/-- A boundary normal at a contacted facet suffices to cover the whole facet
with the same lights which cover its square boundary. -/
theorem facet_covered_of_boundary_normal {K : Set Point} (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) {ι : Type*} (u : ι → Point) {d : ℝ}
    (sk : ∀ x, SkeletonAt d x → ∃ a, x ∈ light K (u a))
    {c : Point} (ck : c ∈ K) (cf : c ∈ Cube d) (i : Fin 4) (side : OnSide d (c i))
    (top : Bool) (support : ∀ x ∈ K, if top then x i ≤ c i else c i ≤ x i)
    (boundary : facetNormal i top ∈ frontier (normalCone K c)) :
    ∀ x ∈ Cube d, x i = c i → ∃ a, x ∈ light K (u a) := by
  apply facet_fill hc u sk ck cf i side
  apply covered_unless_exceptional hc hi u sk cf i side
  exact fun h => boundary.2 ((sharp_iff_interior_facetNormal i top support).mp h.1)

end Hadwiger
