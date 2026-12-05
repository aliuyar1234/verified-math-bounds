import Hadwiger.Contacts
import Mathlib.Analysis.Normed.Module.HahnBanach

open Set Metric
open scoped Topology

namespace Hadwiger

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous outward normals in the ordinary dual space. -/
def normalCone (K : Set E) (c : E) : Set (E →L[ℝ] ℝ) :=
  {f | ∀ x ∈ K, f (x-c) ≤ 0}

/-- Interior normality is exactly a uniform positive supporting margin per
unit distance from the contact. -/
theorem interior_normalCone_iff {K : Set E} {c : E} (f : E →L[ℝ] ℝ) :
    f ∈ interior (normalCone K c) ↔ ∃ e : ℝ, 0 < e ∧ ∀ x ∈ K, e * ‖x-c‖ ≤ -f (x-c) := by
  constructor
  · intro hf
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hf)
    have hpos : 0 < r/2 := by linarith
    refine ⟨r/2,hpos,fun x hx => ?_⟩
    obtain ⟨g,hg,hval⟩ := exists_dual_vector'' ℝ (x-c)
    have hm : f + (r/2) • g ∈ ball f r := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hpos]
      nlinarith [mul_le_mul_of_nonneg_left hg hpos.le]
    have h := hball hm x hx
    simp [hval,smul_eq_mul] at h
    rw [map_sub]
    linarith
  · rintro ⟨e,he,h⟩
    apply mem_interior_iff_mem_nhds.mpr
    refine Metric.mem_nhds_iff.mpr ⟨e,he,?_⟩
    intro g hg x hx
    have hg' : ‖g-f‖ ≤ e := (show ‖g-f‖ < e by simpa [mem_ball,dist_eq_norm] using hg).le
    have hop := ((g-f).le_opNorm (x-c)).trans
      (mul_le_mul_of_nonneg_right hg' (norm_nonneg _))
    have ha := (le_abs_self ((g-f) (x-c))).trans hop
    change g (x-c) - f (x-c) ≤ e * ‖x-c‖ at ha
    linarith [h x hx]

def facetNormal {n : ℕ} (i : Fin n) (top : Bool) : Space n →L[ℝ] ℝ :=
  if top then ContinuousLinearMap.proj i else -(ContinuousLinearMap.proj i)

theorem sharp_iff_interior_facetNormal {n : ℕ} {K : Set (Space n)} {c : Space n}
    (i : Fin n) (top : Bool)
    (support : ∀ x ∈ K, if top then x i ≤ c i else c i ≤ x i) :
    Sharp K c i ↔ facetNormal i top ∈ interior (normalCone K c) := by
  rw [interior_normalCone_iff]
  have val (x) (hx : x ∈ K) : -facetNormal i top (x-c) = |x i-c i| := by
    cases top
    · have h : c i ≤ x i := support x hx
      simp [facetNormal,abs_of_nonneg (sub_nonneg.mpr h)]
    · have h : x i ≤ c i := support x hx
      simp [facetNormal,abs_of_nonpos (sub_nonpos.mpr h)]
  constructor <;> rintro ⟨e,he,h⟩ <;> refine ⟨e,he,fun x hx => ?_⟩
  · rw [val x hx]
    exact h x hx
  · rw [← val x hx]
    exact h x hx

end Hadwiger
