import AmbidextrousSofa.Width
import AmbidextrousSofa.Walls
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace AmbidextrousSofa
open Set unitInterval MeasureTheory Real
open scoped Pointwise

def normalized (s : Set Plane) (o : Plane) (z : ℝ) : Set Plane :=
  (fun p : Plane => z • (p-o)) '' s

theorem normalized_area (s : Set Plane) (o : Plane) (z : ℝ) :
    volume (normalized s o z) = ENNReal.ofReal (z^2)*volume s := by
  let : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have he : normalized s o z = z • ((fun p : Plane => o+p) ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p-o, by simpa [add_comm o] using hp, rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨o+p,hp,by simp [add_comm o]⟩
  rw [he, Measure.addHaar_smul, measure_preimage_add]
  simp [Module.finrank_prod, abs_of_nonneg (sq_nonneg z)]

theorem normalized_compact {s : Set Plane} (hs : IsCompact s) (o : Plane) (z : ℝ) :
    IsCompact (normalized s o z) := hs.image (by fun_prop)

theorem normalized_connected {s : Set Plane} (hs : IsConnected s) (o : Plane) (z : ℝ) :
    IsConnected (normalized s o z) := hs.image _ (by fun_prop)

theorem normalize_first {s : Set Plane} {θ : ℝ} {v : Plane}
    (pose : ∀ p ∈ s, place θ v p ∈ firstHall) (o : Plane) {z : ℝ} (hz : 0 ≤ z) :
    UpwardPose (normalized s o z) (cos θ) (sin θ) z := by
  let c := cos θ
  let sn := sin θ
  let X := c*o.1-sn*o.2+v.1
  let Y := sn*o.1+c*o.2+v.2
  refine ⟨z*(1-X), -z*Y, ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  have hs := pose p hp
  change _ ≤ 1 ∧ 0 ≤ _ ∧ (0 ≤ _ ∨ _ ≤ 1) at hs
  simp only [place] at hs
  have h₁ := mul_le_mul_of_nonneg_left hs.1 hz
  have h₂ := mul_le_mul_of_nonneg_left hs.2.1 hz
  change c*(z*(p.1-o.1))-sn*(z*(p.2-o.2)) ≤ _ ∧
    _ ≤ sn*(z*(p.1-o.1))+c*(z*(p.2-o.2)) ∧ _
  dsimp only [X,Y,c,sn] at *
  refine ⟨by linarith only [h₁], by linarith only [h₂], ?_⟩
  rcases hs.2.2 with h | h
  · left
    change _ ≤ cos θ*(z*(p.1-o.1))-sin θ*(z*(p.2-o.2))
    linarith only [mul_le_mul_of_nonneg_left h hz]
  · right
    change sin θ*(z*(p.1-o.1))+cos θ*(z*(p.2-o.2)) ≤ _
    linarith only [mul_le_mul_of_nonneg_left h hz]

theorem normalize_second {s : Set Plane} {θ g : ℝ} {v : Plane}
    (pose : ∀ p ∈ s, place θ v p ∈ secondHall g) (o : Plane) {z : ℝ} (hz : 0 ≤ z) :
    UpwardPose (flipY z '' normalized s o z) (sin θ) (cos θ) z := by
  let X := cos θ*o.1-sin θ*o.2+v.1
  let Y := sin θ*o.1+cos θ*o.2+v.2
  let A := z*(1+g-Y-cos θ)
  let B := z*(-X+sin θ)
  refine ⟨A,B,?_⟩
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  have hs := mem_secondHall.mp (pose p hp)
  simp only [place] at hs
  let U := sin θ*(z*(p.1-o.1))-cos θ*(z-z*(p.2-o.2))
  let W := cos θ*(z*(p.1-o.1))+sin θ*(z-z*(p.2-o.2))
  change U ≤ A ∧ B ≤ W ∧ (A-z ≤ U ∨ W ≤ B+z)
  dsimp only [U,W,A,B,X,Y]
  refine ⟨by linarith only [mul_le_mul_of_nonneg_left hs.2.1 hz],
    by linarith only [mul_le_mul_of_nonneg_left hs.1 hz], ?_⟩
  rcases hs.2.2 with h | h
  · right; linarith only [mul_le_mul_of_nonneg_left h hz]
  · left; linarith only [mul_le_mul_of_nonneg_left h hz]

end AmbidextrousSofa
