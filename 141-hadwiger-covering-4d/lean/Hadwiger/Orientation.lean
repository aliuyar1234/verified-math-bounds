import Hadwiger.Opposite
import Hadwiger.Position

open Set
open scoped Matrix

namespace Hadwiger

/-- Choose which support is called the top in each coordinate. -/
private def sign (s : Fin 4 → Bool) (x : Row) : Row := fun k => if s k then -x k else x k

private noncomputable def reflectAxes (s : Fin 4 → Bool) : Row ≃ᴬ[ℝ] Row :=
  let L : Row ≃ₗ[ℝ] Row := {
    toFun := sign s
    invFun := sign s
    left_inv := fun x => by ext k; cases h : s k <;> simp [sign,h]
    right_inv := fun x => by ext k; cases h : s k <;> simp [sign,h]
    map_add' := fun x y => by ext k; cases h : s k <;> simp [sign,h,add_comm]
    map_smul' := fun a x => by ext k; cases h : s k <;> simp [sign,h] }
  L.toContinuousLinearEquiv.toContinuousAffineEquiv.trans
    (ContinuousAffineEquiv.constVAdd ℝ Row (fun k => if s k then 1 else 0))

private theorem reflect_apply (s : Fin 4 → Bool) (x : Row) (k : Fin 4) :
    reflectAxes s x k = if s k then 1-x k else x k := by
  change (if s k then 1 else 0) + sign s x k = _
  cases h : s k <;> simp [sign,h,sub_eq_add_neg]

private theorem coordinate_dist (s : Fin 4 → Bool) (x y : Row) (k : Fin 4) :
    |reflectAxes s x k - reflectAxes s y k| = |x k - y k| := by
  cases h : s k <;> simp [reflect_apply,h,abs_sub_comm]

private theorem reflect_norm (s : Fin 4 → Bool) (x y : Row) :
    ‖reflectAxes s x - reflectAxes s y‖ = ‖x-y‖ := by
  apply le_antisymm <;> apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr <;> intro k
  · exact (coordinate_dist s x y k).le.trans (norm_le_pi_norm (x-y) k)
  · exact (coordinate_dist s x y k).ge.trans (norm_le_pi_norm (reflectAxes s x-reflectAxes s y) k)

private theorem reflect_sharp {K : Set Row} (s : Fin 4 → Bool) (x : Row) (i : Fin 4)
    (h : Sharp (reflectAxes s '' K) (reflectAxes s x) i) : Sharp K x i := by
  obtain ⟨e,he,h⟩ := h
  refine ⟨e,he,fun y hy => ?_⟩
  simpa only [reflect_norm,coordinate_dist] using h _ (mem_image_of_mem _ hy)

theorem exists_position {K : Set Row} (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) : ∃ T : Row ≃ᴬ[ℝ] Row, Nonempty (Position (T '' K)) := by
  classical
  obtain ⟨T,box,⟨a,ha⟩,extreme⟩ := affine_width_position hk hc hi
  let L := T '' K
  let s (i : Fin 4) := decide (Sharp L (a i) i)
  let b (i : Fin 4) := a i + Pi.single i (1 : ℝ)
  let low (i : Fin 4) := if s i then b i else a i
  let high (i : Fin 4) := if s i then a i else b i
  have hlow i : low i ∈ L := by
    dsimp [low]
    split
    exacts [(ha i).2,(ha i).1]
  have hhigh i : high i ∈ L := by
    dsimp [high]
    split
    exacts [(ha i).1,(ha i).2]
  have chord (i) : reflectAxes s (low i) + Pi.single i 1 = reflectAxes s (high i) := by
    ext j
    by_cases h : i = j
    · subst j
      cases h' : s i <;> simp [low,high,b,reflect_apply,h']
      all_goals ring
    · cases h' : s i <;> cases hj : s j <;> simp [low,high,b,reflect_apply,h',hj,Ne.symm h]
  refine ⟨T.trans (reflectAxes s), ?_⟩
  change Nonempty (Position ((reflectAxes s ∘ T) '' K))
  rw [Set.image_comp]
  refine ⟨⟨?_,fun i => reflectAxes s (low i),fun i => mem_image_of_mem _ (hlow i),
    fun i => (chord i) ▸ mem_image_of_mem _ (hhigh i),?_⟩⟩
  · rintro _ ⟨x,hx,rfl⟩ i
    have := box hx i
    cases h : s i <;> simp [reflect_apply,h] <;> constructor <;> linarith
  · intro i h
    have hs := reflect_sharp s (low i) i h
    by_cases hl : Sharp L (a i) i
    · have hboth := opposite_not_both_sharp box (ha i).1 (ha i).2 (extreme i)
      exact hboth ⟨hl, by simpa [low,s,hl,b] using hs⟩
    · have eq : low i = a i := by simp [low,s,hl]
      exact hl (eq ▸ hs)

end Hadwiger
