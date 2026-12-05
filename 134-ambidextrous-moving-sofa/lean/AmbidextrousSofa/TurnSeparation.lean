import AmbidextrousSofa.DeficitIntegral
import AmbidextrousSofa.Walls

namespace AmbidextrousSofa
open Set MeasureTheory

structure PoseSupport where
  leftSlope : ℝ
  rightSlope : ℝ
  leftOffset : ℝ
  rightOffset : ℝ
  innerLeft : ℝ
  innerRight : ℝ

noncomputable def PoseSupport.fromWalls (s : Set Plane) (c sn z : ℝ) : PoseSupport where
  leftSlope := sn/c
  rightSlope := c/sn
  leftOffset := leftWall s c sn/c
  rightOffset := rightWall s c sn/sn
  innerLeft := leftWall s c sn/c+z*(1/c-1)
  innerRight := rightWall s c sn/sn+z*(1/sn-1)

def PoseSupport.leftLoss (p : PoseSupport) (x : ℝ) := p.leftOffset-p.leftSlope*x
def PoseSupport.rightLoss (p : PoseSupport) (x : ℝ) := p.rightOffset-p.rightSlope*(1-x)
def PoseSupport.innerLoss (p : PoseSupport) (x : ℝ) :=
  min (p.leftSlope*x-p.innerLeft) (p.rightSlope*(1-x)-p.innerRight)

def PoseSupport.valid (p : PoseSupport) (s : Set Plane) (z : ℝ) :=
  ∀ v ∈ s, p.leftLoss v.1 ≤ v.2 ∧ p.rightLoss v.1 ≤ v.2 ∧ p.innerLoss v.1 ≤ z-v.2

theorem PoseSupport.fromWalls_valid {s : Set Plane} (hs : IsCompact s) (hn : s.Nonempty)
    {c sn z : ℝ} (hc : 0 < c) (hsn : 0 < sn) (pose : UpwardPose s c sn z) :
    (PoseSupport.fromWalls s c sn z).valid s z := by
  intro p hp
  obtain ⟨hl,hu⟩ := normalized_walls hs hn hc hsn pose hp
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hl
  have he (P x : ℝ) : P/c-sn/c*x = (P-sn*x)/c := by ring
  have he' (P x : ℝ) : P/sn-c/sn*x = (P-c*x)/sn := by ring
  have hi (P x : ℝ) : sn/c*x-(P/c+z*(1/c-1)) = z-(P+z-sn*x)/c := by ring
  have hi' (P x : ℝ) : c/sn*x-(P/sn+z*(1/sn-1)) = z-(P+z-c*x)/sn := by ring
  dsimp [fromWalls,leftLoss,rightLoss,innerLoss]
  rw [he,he',hi,hi']
  refine ⟨h₁,h₂,?_⟩
  rcases le_max_iff.mp hu with h | h
  · exact (min_le_left ..).trans (sub_le_sub_left h _)
  · exact (min_le_right ..).trans (sub_le_sub_left h _)

noncomputable def maximumLoss (ps : List PoseSupport) (f : PoseSupport → ℝ) : ℝ :=
  ps.foldr (fun p a => max (f p) a) 0

private theorem maximumLoss_le (ps : List PoseSupport) (f : PoseSupport → ℝ) {v : ℝ}
    (hv : 0 ≤ v) (hall : ∀ p ∈ ps, f p ≤ v) : maximumLoss ps f ≤ v := by
  induction ps with
  | nil => exact hv
  | cons p ps ih =>
    exact max_le (hall p (by simp)) (ih (fun u hu => hall u (List.mem_cons_of_mem _ hu)))

theorem maximumLoss_nonneg (ps : List PoseSupport) (f : PoseSupport → ℝ) : 0 ≤ maximumLoss ps f := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact ih.trans (le_max_right ..)

noncomputable def turnLoss (ps : List PoseSupport) (x : ℝ) : ℝ :=
  if x ≤ 1/4 then maximumLoss ps (fun p => p.leftLoss x)
  else if 3/4 ≤ x then maximumLoss ps (fun p => p.rightLoss x)
  else maximumLoss ps (fun p => p.innerLoss x)

theorem turnLoss_nonneg (ps : List PoseSupport) (x : ℝ) : 0 ≤ turnLoss ps x := by
  unfold turnLoss
  split
  · exact maximumLoss_nonneg .. 
  · split <;> exact maximumLoss_nonneg ..

theorem turnLoss_measurable (ps : List PoseSupport) : Measurable (turnLoss ps) := by
  have hm (F : PoseSupport → ℝ → ℝ) (hf : ∀ p, Continuous (F p)) :
      Continuous (fun x => maximumLoss ps (fun p => F p x)) := by
    induction ps with
    | nil => exact continuous_const
    | cons p ps ih => exact (hf p).max ih
  apply Measurable.ite measurableSet_Iic
  · exact (hm PoseSupport.leftLoss (by intro p; unfold PoseSupport.leftLoss; fun_prop)).measurable
  · apply Measurable.ite measurableSet_Ici
    · exact (hm PoseSupport.rightLoss (by intro p; unfold PoseSupport.rightLoss; fun_prop)).measurable
    · exact (hm PoseSupport.innerLoss (by intro p; unfold PoseSupport.innerLoss; fun_prop)).measurable

theorem paired_loss_bound {s : Set Plane} {z : ℝ} (hs : IsCompact s)
    (proj : Prod.fst '' s = Icc 0 1) (box : ∀ p ∈ s, p.2 ∈ Icc 0 z)
    (p q : List PoseSupport) (h₁ : ∀ r ∈ p, r.valid s z)
    (h₂ : ∀ r ∈ q, r.valid (flipY z '' s) z)
    {x : ℝ} (hx : x ∈ Icc 0 1) : turnLoss p x+turnLoss q x ≤ Slices.deficit s z x := by
  obtain ⟨hl,hu⟩ := Slices.extrema_mem hs (proj.symm ▸ hx)
  have hl' := mem_image_of_mem (flipY z) hl
  have hu' := mem_image_of_mem (flipY z) hu
  have hL := box _ hl
  have hU := box _ hu
  unfold turnLoss Slices.deficit
  split
  · apply add_le_add
    · exact maximumLoss_le _ _ hL.1 (fun r hr => (h₁ r hr _ hl).1)
    · exact maximumLoss_le _ _ (sub_nonneg.mpr hU.2) (fun r hr => (h₂ r hr _ hu').1)
  · split
    · apply add_le_add
      · exact maximumLoss_le _ _ hL.1 (fun r hr => (h₁ r hr _ hl).2.1)
      · exact maximumLoss_le _ _ (sub_nonneg.mpr hU.2) (fun r hr => (h₂ r hr _ hu').2.1)
    · rw [add_comm (Slices.lower s x)]
      apply add_le_add
      · exact maximumLoss_le _ _ (sub_nonneg.mpr hU.2) (fun r hr => (h₁ r hr _ hu).2.2)
      · apply maximumLoss_le _ _ hL.1
        intro r hr
        have h := (h₂ r hr _ hl').2.2
        simpa [flipY] using h

noncomputable def turnEnergy (ps : List PoseSupport) : ℝ := ∫ x in Icc (0:ℝ) 1, turnLoss ps x

theorem separated_turn_areas {s : Set Plane} {z : ℝ} (hs : IsCompact s)
    (proj : Prod.fst '' s = Icc 0 1) (box : ∀ p ∈ s, p.2 ∈ Icc 0 z)
    (p q : List PoseSupport) (h₁ : ∀ r ∈ p, r.valid s z)
    (h₂ : ∀ r ∈ q, r.valid (flipY z '' s) z) :
    (volume s).toReal + turnEnergy p+turnEnergy q ≤ z := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  have hbound : (fun x => turnLoss p x+turnLoss q x) ≤ᵐ[μ] Slices.deficit s z := by
    exact (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ (fun x hx =>
      paired_loss_bound hs proj box p q h₁ h₂ hx))
  have hi := Slices.deficit_integrable hs proj box
  have hp : Integrable (turnLoss p) μ := hi.mono' (turnLoss_measurable p).aestronglyMeasurable (by
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (turnLoss_nonneg ..)]
    linarith [turnLoss_nonneg q x])
  have hq : Integrable (turnLoss q) μ := hi.mono' (turnLoss_measurable q).aestronglyMeasurable (by
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (turnLoss_nonneg ..)]
    linarith [turnLoss_nonneg p x])
  have hu := integral_mono_ae (hp.add hq) hi hbound
  simp only [Pi.add_apply,integral_add hp hq] at hu
  change turnEnergy p + turnEnergy q ≤ _ at hu
  linarith [Slices.deficit_area hs proj box]

end AmbidextrousSofa
