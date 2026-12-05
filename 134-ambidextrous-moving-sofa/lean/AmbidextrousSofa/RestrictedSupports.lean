import AmbidextrousSofa.TurnSeparation
import AmbidextrousSofa.PhysicalSupports

namespace AmbidextrousSofa
open Set MeasureTheory

theorem term_le_maximum (ps : List PoseSupport) (f : PoseSupport → ℝ) {p : PoseSupport} (hp : p ∈ ps) :
    f p ≤ maximumLoss ps f := by
  induction ps with
  | nil => contradiction
  | cons a ps ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · exact le_max_left ..
    · exact (ih h).trans (le_max_right ..)

theorem maximum_le_bound (ps : List PoseSupport) (f : PoseSupport → ℝ) {v : ℝ} (hn : 0≤v)
    (hh : ∀ p ∈ ps, f p≤v) : maximumLoss ps f ≤ v := by
  induction ps with
  | nil => exact hn
  | cons a ps ih => exact max_le (hh a (by simp)) (ih (fun u hu => hh u (List.mem_cons_of_mem _ hu)))

theorem maximum_cont (ps : List PoseSupport) (F : PoseSupport → ℝ → ℝ) (hc : ∀ p, Continuous (F p)) :
    Continuous (fun x => maximumLoss ps (fun p => F p x)) := by
  induction ps with
  | nil => exact continuous_const
  | cons a ps ih => exact (hc a).max ih

def PoseSupport.slopeOn (p : PoseSupport) (right : Bool) := if right then p.rightSlope else p.leftSlope
def PoseSupport.offsetOn (p : PoseSupport) (right : Bool) := if right then p.rightOffset else p.leftOffset

noncomputable def quarterProfile (ps : List PoseSupport) (right : Bool) (x : ℝ) :=
  maximumLoss ps (fun p => p.offsetOn right-p.slopeOn right*x)

def quarterGraph (ps : List PoseSupport) (right : Bool) : Set Plane :=
  (fun x : ℝ => (x,quarterProfile ps right x)) '' Icc 0 (1/4:ℝ)

theorem quarterGraph_compact (ps : List PoseSupport) (right : Bool) : IsCompact (quarterGraph ps right) :=
  isCompact_Icc.image (continuous_id.prodMk (maximum_cont ps _ (fun p => by fun_prop)))

theorem quarterGraph_nonempty (ps : List PoseSupport) (right : Bool) : (quarterGraph ps right).Nonempty :=
  (nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1/4)).image _

noncomputable def raised (ps : List PoseSupport) (right : Bool) (p : PoseSupport) :=
  support (quarterGraph ps right) (p.slopeOn right)

theorem raise_bounds (ps : List PoseSupport) (right : Bool) (p : PoseSupport) (hp : p ∈ ps) :
    p.offsetOn right ≤ raised ps right p ∧
    ∀ x ∈ Icc 0 (1/4:ℝ), raised ps right p-p.slopeOn right*x ≤ quarterProfile ps right x := by
  have hc := quarterGraph_compact ps right
  have hn := quarterGraph_nonempty ps right
  constructor
  · obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := support_attained hc hn (p.slopeOn right)
    change quarterProfile ps right x+p.slopeOn right*x=raised ps right p at he
    have hh := term_le_maximum ps (fun q => q.offsetOn right-q.slopeOn right*x) hp
    change p.offsetOn right-p.slopeOn right*x ≤ quarterProfile ps right x at hh
    linarith
  · intro x hx
    have hh := support_le hc (p.slopeOn right) (mem_image_of_mem (fun x => (x,quarterProfile ps right x)) hx)
    change raised ps right p ≤ quarterProfile ps right x+p.slopeOn right*x at hh
    linarith

noncomputable def restrictedPose (ps : List PoseSupport) (p : PoseSupport) : PoseSupport :=
  { p with
    leftOffset := raised ps false p
    rightOffset := raised ps true p
    innerLeft := p.innerLeft+(raised ps false p-p.leftOffset)
    innerRight := p.innerRight+(raised ps true p-p.rightOffset) }

theorem restricted_profile (ps : List PoseSupport) (right : Bool) {x : ℝ} (hx : x ∈ Icc 0 (1/4:ℝ)) :
    quarterProfile (ps.map (restrictedPose ps)) right x=quarterProfile ps right x := by
  have hs (p) : (restrictedPose ps p).slopeOn right=p.slopeOn right := by cases right <;>rfl
  have ho (p) : (restrictedPose ps p).offsetOn right=raised ps right p := by cases right <;>rfl
  apply le_antisymm
  · apply maximum_le_bound _ _ (maximumLoss_nonneg ..)
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    rw [ho,hs]
    exact (raise_bounds ps right p hp).2 x hx
  · apply maximum_le_bound _ _ (maximumLoss_nonneg ..)
    intro p hp
    have hh := term_le_maximum (ps.map (restrictedPose ps)) (fun q => q.offsetOn right-q.slopeOn right*x)
      (List.mem_map_of_mem hp)
    rw [ho,hs] at hh
    exact (sub_le_sub_right (raise_bounds ps right p hp).1 _).trans hh

theorem restricted_loss (ps : List PoseSupport) {x : ℝ} (hx : x ∈ Icc 0 1) :
    turnLoss (ps.map (restrictedPose ps)) x ≤ turnLoss ps x := by
  unfold turnLoss
  split_ifs with h h'
  · exact (restricted_profile ps false ⟨hx.1,h⟩).le
  · exact (restricted_profile ps true (x:=1-x) ⟨by linarith [hx.2],by linarith⟩).le
  · apply maximum_le_bound _ _ (maximumLoss_nonneg ..)
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    apply le_trans _ (term_le_maximum ps (fun q => q.innerLoss x) hp)
    have hl := (raise_bounds ps false p hp).1
    have hr := (raise_bounds ps true p hp).1
    change p.leftOffset ≤ raised ps false p at hl
    change p.rightOffset ≤ raised ps true p at hr
    apply min_le_min <;> dsimp only [restrictedPose] <;> linarith

theorem restricted_energy (ps : List PoseSupport) :
    turnEnergy (ps.map (restrictedPose ps)) ≤ turnEnergy ps := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  have hi (qs : List PoseSupport) : IntegrableOn (turnLoss qs) (Icc 0 1) := by
    let L := fun x => maximumLoss qs (fun p => p.leftLoss x)
    let R := fun x => maximumLoss qs (fun p => p.rightLoss x)
    let C := fun x => maximumLoss qs (fun p => p.innerLoss x)
    have hL : Continuous L := maximum_cont qs _ (fun p => by unfold PoseSupport.leftLoss;fun_prop)
    have hR : Continuous R := maximum_cont qs _ (fun p => by unfold PoseSupport.rightLoss;fun_prop)
    have hC : Continuous C := maximum_cont qs _ (fun p => by unfold PoseSupport.innerLoss;fun_prop)
    have he : turnLoss qs=(Iic (1/4:ℝ)).piecewise L ((Ici (3/4:ℝ)).piecewise R C) := by rfl
    rw [he]
    have iL : Integrable L μ := hL.continuousOn.integrableOn_compact isCompact_Icc
    have iR : Integrable R μ := hR.continuousOn.integrableOn_compact isCompact_Icc
    have iC : Integrable C μ := hC.continuousOn.integrableOn_compact isCompact_Icc
    exact Integrable.piecewise measurableSet_Iic iL.integrableOn
      ((Integrable.piecewise measurableSet_Ici iR.integrableOn iC.integrableOn).integrableOn)
  exact integral_mono_ae (hi _) (hi _) ((ae_restrict_iff' measurableSet_Icc).mpr
    (ae_of_all _ (fun x hx => restricted_loss ps hx)))

end AmbidextrousSofa
