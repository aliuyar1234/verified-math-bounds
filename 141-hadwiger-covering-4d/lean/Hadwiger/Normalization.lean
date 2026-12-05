import Hadwiger.Frame
import Hadwiger.Chords
import Hadwiger.Rays
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Topology.Algebra.Group.Pointwise

open Set Matrix
open scoped Matrix Pointwise BigOperators

namespace Hadwiger

private theorem dot_rep (f : Row →L[ℝ] ℝ) (x : Row) :
    (fun j => f (Pi.single j 1)) ⬝ᵥ x = f x := by
  have he : x = ∑ j, x j • (Pi.single j (1 : ℝ) : Row) := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
  conv_rhs => rw [he,map_sum]
  simp [dotProduct, mul_comm, smul_eq_mul]

/-- Bipolarity specialized to the coordinate vectors, derived by strict
separation from the compact difference body. -/
theorem chords_of_polar_bound {K : Set Row} (hk : IsCompact K) (hc : Convex ℝ K)
    (hn : K.Nonempty) (bound : ∀ w ∈ widthPolar K, ∀ i, w i ≤ 1) : AxisChords K := by
  classical
  have hcompact : IsCompact (K-K) := by
    have eq : K-K = (fun z : Row × Row => z.1-z.2) '' (K ×ˢ K) := by
      ext z
      constructor
      · rintro ⟨x,hx,y,hy,rfl⟩
        exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
      · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
        exact ⟨x,hx,y,hy,rfl⟩
    rw [eq]
    exact (hk.prod hk).image (continuous_fst.sub continuous_snd)
  have hD (i : Fin 4) : Pi.single i 1 ∈ K-K := by
    by_contra hm
    obtain ⟨f,s,hf,hsep⟩ := geometric_hahn_banach_closed_point (hc.sub hc) hcompact.isClosed hm
    obtain ⟨o,ho⟩ := hn
    have hz : (0 : Row) ∈ K-K := ⟨o,ho,o,ho,sub_self o⟩
    have hs : 0 < s := by simpa using hf 0 hz
    let w : Row := fun j => f (Pi.single j 1)
    have hw : s⁻¹ • w ∈ widthPolar K := by
      intro x hx y hy
      rw [smul_dotProduct, smul_eq_mul, ← div_eq_inv_mul, div_le_one hs]
      exact (dot_rep f _).le.trans (hf _ ⟨x,hx,y,hy,rfl⟩).le
    have h := bound _ hw i
    change s⁻¹ * f (Pi.single i 1) ≤ 1 at h
    rw [← div_eq_inv_mul,div_le_one hs] at h
    exact hsep.not_ge h
  have ex (i : Fin 4) : ∃ a : Row, a ∈ K ∧ a + Pi.single i 1 ∈ K := by
    obtain ⟨b,hb,a,ha,e⟩ := hD i
    exact ⟨a,ha,by simpa [← e] using hb⟩
  choose a ha using ex
  exact ⟨a,ha⟩

theorem affine_width_position {K : Set Row} (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) :
    ∃ T : Row ≃ᴬ[ℝ] Row, T '' K ⊆ Cube 1 ∧ AxisChords (T '' K) ∧
      ∀ i : Fin 4, Pi.single i 1 ∈ (widthPolar (T '' K)).extremePoints ℝ := by
  classical
  obtain ⟨M,hpos,hrow,hmax⟩ := exists_extreme_width_frame hk hi
  have hMU : IsUnit M := M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hpos.ne')
  let L : Row ≃L[ℝ] Row := (M.toLinearEquiv' hMU.nonempty_invertible.some).toContinuousLinearEquiv
  let K' : Set Row := L '' K
  have hk' : IsCompact K' := hk.image L.continuous
  have hc' : Convex ℝ K' := hc.linear_image L.toLinearMap
  have hn' : K'.Nonempty := (hi.mono interior_subset).image L
  have pull (w : Row) : w ∈ widthPolar K' ↔ w ᵥ* M ∈ widthPolar K := by
    constructor
    · intro hw x hx y hy
      have h := hw _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      change w ⬝ᵥ (M *ᵥ x - M *ᵥ y) ≤ 1 at h
      rwa [← mulVec_sub,dotProduct_mulVec] at h
    · rintro hw _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      change w ⬝ᵥ (M *ᵥ x - M *ᵥ y) ≤ 1
      rw [← mulVec_sub,dotProduct_mulVec]
      exact hw x hx y hy
  have bounds (w) (hw : w ∈ widthPolar K') (i : Fin 4) : w i ≤ 1 := by
    have h := hmax (M.updateRow i (w ᵥ* M)) (fun k => by
      by_cases h : k = i
      · simpa [h] using (pull w).mp hw
      · simpa [updateRow_ne h] using (hrow k).1)
    rw [vecMul_eq_sum,det_updateRow_sum,smul_eq_mul] at h
    exact (mul_le_mul_iff_left₀ hpos).mp (by simpa using h)
  have ex (i : Fin 4) : Pi.single i 1 ∈ (widthPolar K').extremePoints ℝ := by
    have eid : Pi.single i 1 ᵥ* M = M i := single_one_vecMul i M
    refine ⟨(pull _).mpr (eid ▸ (hrow i).1),?_⟩
    rintro v hv w hw ⟨a,b,ha,hb,hab,he⟩
    apply (vecMul_injective_of_isUnit hMU)
    change v ᵥ* M = Pi.single i 1 ᵥ* M
    rw [eid]
    apply (hrow i).2 ((pull v).mp hv) ((pull w).mp hw)
    refine ⟨a,b,ha,hb,hab,?_⟩
    rw [← smul_vecMul,← smul_vecMul,← add_vecMul,he,eid]
  obtain ⟨a,ha⟩ := chords_of_polar_bound hk' hc' hn' bounds
  let p : Row := fun i => a i i
  let T := L.toContinuousAffineEquiv.trans (ContinuousAffineEquiv.constVAdd ℝ Row (-p))
  have image : T '' K = (fun x : Row => x-p) '' K' := by
    ext x
    simp only [T,K',Set.mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨L y, ⟨y,hy,rfl⟩,by change L y-p = -p + L y; abel⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y,hy,by change -p + L y = L y-p; abel⟩
  refine ⟨T,?_⟩
  rw [image]
  have wd (i) (x y : Row) (hx : x ∈ K') (hy : y ∈ K') : x i-y i ≤ 1 := by
    simpa [single_dotProduct] using (ex i).1 x hx y hy
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ i
    have lb := wd i _ x (ha i).2 hx
    simp at lb
    exact ⟨by change 0 ≤ x i-a i i; linarith,wd i x (a i) hx (ha i).1⟩
  · refine ⟨fun i => a i-p,fun i => ⟨⟨_,(ha i).1,rfl⟩,⟨_,(ha i).2,?_⟩⟩⟩
    change (a i + Pi.single i 1) - p = (a i - p) + Pi.single i 1
    abel
  · have eq : widthPolar ((fun x : Row => x-p) '' K') = widthPolar K' := by
      ext w
      constructor
      · intro hw x hx y hy
        simpa using hw _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      · rintro hw _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        simpa using hw x hx y hy
    rwa [eq]

end Hadwiger
