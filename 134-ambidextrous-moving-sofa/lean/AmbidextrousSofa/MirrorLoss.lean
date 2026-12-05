import AmbidextrousSofa.RestrictedSupports
import AmbidextrousSofa.OrderedIntegral

namespace AmbidextrousSofa
open Set MeasureTheory intervalIntegral

def mirrorPose (p : PoseSupport) : PoseSupport :=
  ⟨p.rightSlope,p.leftSlope,p.rightOffset,p.leftOffset,p.innerRight,p.innerLeft⟩

def mirrorPoses (ps : List PoseSupport) := (ps.map mirrorPose).reverse

private theorem max_map_eq (ps : List PoseSupport) (F : PoseSupport → PoseSupport)
    (f g : PoseSupport → ℝ) (he : ∀ p,f (F p)=g p) :
    maximumLoss (ps.map F).reverse f=maximumLoss ps g := by
  apply le_antisymm
  · apply maximum_le_bound _ _ (maximumLoss_nonneg ..)
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hq)
    rw [he]
    exact term_le_maximum ps g hp
  · apply maximum_le_bound _ _ (maximumLoss_nonneg ..)
    intro p hp
    rw [← he p]
    exact term_le_maximum _ _ (List.mem_reverse.mpr (List.mem_map_of_mem hp))

theorem mirror_loss (ps : List PoseSupport) (x : ℝ) :
    turnLoss (mirrorPoses ps) x=turnLoss ps (1-x) := by
  by_cases h : x≤1/4
  · have h₁ : ¬1-x≤1/4 := by linarith
    have h₂ : 3/4≤1-x := by linarith
    simp only [turnLoss,ite_eq_left h,ite_eq_right h₁,ite_eq_left h₂,mirrorPoses]
    exact max_map_eq ps _ _ _ (fun p => by simp [mirrorPose,PoseSupport.leftLoss,PoseSupport.rightLoss])
  · by_cases hr : 3/4≤x
    · have h₁ : 1-x≤1/4 := by linarith
      simp only [turnLoss,ite_eq_right h,ite_eq_left hr,ite_eq_left h₁,mirrorPoses]
      exact max_map_eq ps _ _ _ (fun p => rfl)
    · have h₁ : ¬1-x≤1/4 := by linarith
      have h₂ : ¬3/4≤1-x := by linarith
      simp only [turnLoss,ite_eq_right h,ite_eq_right hr,ite_eq_right h₁,ite_eq_right h₂,mirrorPoses]
      exact max_map_eq ps _ _ _ (fun p => by simp [mirrorPose,PoseSupport.innerLoss,min_comm])

theorem turnEnergy_interval (ps : List PoseSupport) :
    turnEnergy ps=∫ x in (0:ℝ)..1, turnLoss ps x := by
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,turnEnergy]

theorem mirror_energy (ps : List PoseSupport) : turnEnergy (mirrorPoses ps)=turnEnergy ps := by
  rw [turnEnergy_interval,turnEnergy_interval]
  simp_rw [mirror_loss]
  simpa only [sub_self,sub_zero] using integral_comp_sub_left (f:=turnLoss ps) (a:=(0:ℝ)) (b:=1) 1

theorem mirror_quarter (ps : List PoseSupport) (side : Bool) (x : ℝ) :
    quarterProfile (mirrorPoses ps) side x=quarterProfile ps (!side) x := by
  apply max_map_eq ps mirrorPose
  intro p
  cases side <;>rfl

theorem mirror_quarter_support (ps : List PoseSupport) (side : Bool) (t : ℝ) :
    support (quarterGraph (mirrorPoses ps) side) t = support (quarterGraph ps (!side)) t := by
  unfold quarterGraph
  simp_rw [mirror_quarter]

theorem choose_reflection (ps : List PoseSupport) (t : ℝ) :
    ∃ qs, (qs=ps ∨ qs=mirrorPoses ps) ∧ turnEnergy qs=turnEnergy ps ∧
      support (quarterGraph qs true) t ≤ support (quarterGraph qs false) t := by
  rcases le_total (support (quarterGraph ps true) t) (support (quarterGraph ps false) t) with h | h
  · exact ⟨ps,Or.inl rfl,rfl,h⟩
  · exact ⟨mirrorPoses ps,Or.inr rfl,mirror_energy ps,by simpa only [mirror_quarter_support,Bool.not_true,Bool.not_false] using h⟩

end AmbidextrousSofa
