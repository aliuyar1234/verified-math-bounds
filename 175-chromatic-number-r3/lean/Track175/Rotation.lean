module

public import Track175.Line
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-! A probability law on orthogonal changes of coordinates in three-space.
We act by the inverse so that left invariance suffices. -/
noncomputable section
namespace Track175.Rotation

open MeasureTheory Metric Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 1000000

abbrev Operator := Space →L[ℝ] Space
abbrev Group3 : Type := ↥(unitary Operator)

instance adjoint_cont : ContinuousStar Operator :=
  ⟨(ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Space) (F := Space)).continuous⟩

instance compact : CompactSpace Group3 := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0:Operator) 1).of_isClosed_subset isClosed_unitary
  intro u hu
  rw [mem_closedBall, dist_zero_right]
  exact (CStarRing.norm_of_mem_unitary hu).le

def law : Measure Group3 := Measure.haarMeasure ⊤

instance : Measure.IsHaarMeasure law := by unfold law; infer_instance

instance : IsProbabilityMeasure law := by
  constructor
  exact Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Group3))

def action (g : Group3) : Space ≃ₗᵢ[ℝ] Space := Unitary.linearIsometryEquiv g⁻¹

theorem action_mul (g h : Group3) (x : Space) :
    action (g*h) x = action h (action g x) := by
  rw [action, mul_inv_rev, map_mul]
  rfl

theorem action_onto (e : Space ≃ₗᵢ[ℝ] Space) : ∃ g, action g = e := by
  refine ⟨(Unitary.linearIsometryEquiv.symm e)⁻¹, ?_⟩
  rw [action, inv_inv, MulEquiv.apply_symm_apply]

theorem action_continuous : Continuous (fun p : Group3 × Space => action p.1 p.2) := by
  have hv : Continuous (fun p : Group3 × Space => ((p.1⁻¹:Group3) : Operator)) :=
    continuous_subtype_val.comp (continuous_fst.inv)
  exact hv.clm_apply continuous_snd

theorem orbit (x : Space) : Continuous (fun g => action g x) :=
  action_continuous.comp (continuous_id.prodMk continuous_const)

theorem same_length {x y : Space} (h : ‖x‖ = ‖y‖) : ∃ g, action g x = y := by
  obtain ⟨g,hg⟩ := action_onto (ℝ ∙ (x-y))ᗮ.reflection
  exact ⟨g,by rw [hg, Submodule.reflection_sub h]⟩

theorem same_triangle {x y u v : Space} (hx : ‖x‖ = ‖u‖) (hy : ‖y‖ = ‖v‖)
    (hd : ‖x-y‖ = ‖u-v‖) : ∃ g, action g x = u ∧ action g y = v := by
  obtain ⟨g,hg⟩ := same_length hx
  let w := action g y
  have hw : ‖w‖ = ‖v‖ := ((action g).norm_map y).trans hy
  have hm : ‖u-w‖ = ‖u-v‖ := by
    rw [← hd, ← hg, ← map_sub (action g), LinearIsometryEquiv.norm_map]
  have ho : u ∈ (ℝ ∙ (w-v))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right]
    have h1 := norm_sub_sq_real u w
    have h2 := norm_sub_sq_real u v
    rw [hw,hm] at h1
    linarith
  obtain ⟨k,hk⟩ := action_onto (ℝ ∙ (w-v))ᗮ.reflection
  refine ⟨g*k, ?_, ?_⟩
  · rw [action_mul,hg,hk,Submodule.reflection_mem_subspace_eq_self ho]
  · rw [action_mul,hk]; exact Submodule.reflection_sub hw

def mean (f : Space → ℝ) (x : Space) := ∫ g, f (action g x) ∂law

theorem radial_mean (f : Space → ℝ) {x y : Space} (h : ‖x‖ = ‖y‖) :
    mean f x = mean f y := by
  obtain ⟨g,rfl⟩ := same_length h
  have he := integral_mul_left_eq_self (μ := law) (fun k => f (action k x)) g
  simp only [action_mul] at he
  exact he.symm

theorem triangle_mean (f : Space → Space → ℝ) {x y u v : Space} (hx : ‖x‖ = ‖u‖)
    (hy : ‖y‖ = ‖v‖) (hd : ‖x-y‖ = ‖u-v‖) :
    (∫ g, f (action g x) (action g y) ∂law) = ∫ g, f (action g u) (action g v) ∂law := by
  obtain ⟨g,rfl,rfl⟩ := same_triangle hx hy hd
  have he := integral_mul_left_eq_self (μ := law) (fun k => f (action k x) (action k y)) g
  simp only [action_mul] at he
  exact he.symm

end Track175.Rotation
