import MartonPFR.R5Results.Tables
import MartonPFR.StageBootstrap
import MartonPFR.R5KLChain

open Convexity
open scoped Classical

namespace MartonPFR.Certificate.R5Common
open R5KL
noncomputable section

def DiagonalRows (t : CommonTargets) (b : ℝ) : Prop :=
  ∀ (T : Type) [Fintype T] [AddCommGroup T] [Module (ZMod 2) T] (τ : StdSimplex ℝ T → ℝ),
    Admissible τ → DiagramLicenses τ t.diagonal.value t.general.value t.points → ∀ P,
      minimumCost τ ≤ τ P+τ P+b*ruzsaDistance P P

def GeneralRows (t : CommonTargets) (b : ℝ) : Prop :=
  ∀ (T : Type) [Fintype T] [AddCommGroup T] [Module (ZMod 2) T] (τ : StdSimplex ℝ T → ℝ),
    Admissible τ → DiagramLicenses τ t.diagonal.value t.general.value t.points → ∀ P Q,
      minimumCost τ ≤ τ P+τ Q+b*ruzsaDistance P Q

theorem closeCommon (d : DiagonalRows commonTargets improvedTargets.diagonal.value)
    (g : GeneralRows commonTargets improvedTargets.general.value)
    (c : SymmetricRows curves.common commonTargets.diagonal.value commonTargets.general.value contraction.value) :
    CommonFamily improvedTargets 1 1 := by
  have hr : 0 ≤ contraction.value := by norm_num [contraction,KLCap.value]
  have lt : contraction.value < 1 := by norm_num [contraction,KLCap.value]
  have A : CommonFamily commonTargets 1 1 := by
    apply common_simultaneous_bootstrap commonTargets hr lt common_initial
    intro s hs prior T _ _ _ τ h
    have lic := prior.licenses hs τ h
    have adm := admissible_unscale hs h
    constructor
    · intro P
      have W := d T τ adm lic P
      have M : improvedTargets.diagonal.value ≤ contraction.value*commonTargets.diagonal.value := by
        norm_num [improvedTargets,contraction,commonTargets,KLCap.value]
      linarith only [W,mul_le_mul_of_nonneg_right M (ruzsaDistance_nonneg P P)]
    · intro P Q
      have W := g T τ adm lic P Q
      have M : improvedTargets.general.value ≤ contraction.value*commonTargets.general.value := by
        norm_num [improvedTargets,contraction,commonTargets,KLCap.value]
      linarith only [W,mul_le_mul_of_nonneg_right M (ruzsaDistance_nonneg P Q)]
    · exact common_cyclic_step hs hr prior c τ h
  intro T _ _ _ τ h
  have adm : Admissible τ := by simpa using h
  have lic := A.licenses (le_refl 1) τ h
  constructor
  · intro P
    have L := d T τ adm lic P
    linarith only [L]
  · intro P Q
    simpa only [one_mul] using g T τ adm lic P Q
  · exact (A T τ h).cyclic

private theorem special_start {s : ℝ} (hs : 1≤s) : SpecialFamily curves.special s 16 := by
  apply special_initial _ hs
  · intro j
    have h : ∀ i : Fin curves.special.size, curves.special[i].den ≤ curves.special[i].a ∧ 0 < curves.special[i].den := by decide +kernel
    obtain ⟨hl,hd⟩ := h j
    apply (le_div_iff₀ (by exact_mod_cast hd)).2
    simpa only [one_mul] using (show (curves.special[j].den:ℝ) ≤ _ by exact_mod_cast hl)
  · intro j
    have h : ∀ i : Fin curves.special.size, curves.special[i].den ≤ curves.special[i].b ∧ 0 < curves.special[i].den := by decide +kernel
    obtain ⟨hl,hd⟩ := h j
    apply (le_div_iff₀ (by exact_mod_cast hd)).2
    simpa only [one_mul] using (show (curves.special[j].den:ℝ) ≤ _ by exact_mod_cast hl)

theorem closeCurves (all : CommonFamily improvedTargets 1 1)
    (special : SymmetricRows curves.special curves.base.value commonTargets.general.value contraction.value) : curves.Licensed := by
  have common : CommonFamily commonTargets 1 1 := by
    intro T _ _ _ τ h
    have W := all T τ h
    constructor
    · intro P
      apply (W.diagonal P).trans
      have C : improvedTargets.diagonal.value ≤ commonTargets.diagonal.value := by
        norm_num [improvedTargets,commonTargets,KLCap.value]
      linarith only [mul_le_mul_of_nonneg_right C (ruzsaDistance_nonneg P P)]
    · intro P Q
      apply (W.general P Q).trans
      have C : improvedTargets.general.value ≤ commonTargets.general.value := by
        norm_num [improvedTargets,commonTargets,KLCap.value]
      linarith only [mul_le_mul_of_nonneg_right C (ruzsaDistance_nonneg P Q)]
    · exact W.cyclic
  constructor
  · intro T _ _ _ P j w F
    have H := (all T (klPenalty P) (by simpa using admissible_klPenalty P)).cyclic j w F
    rw [minimumCost_klPenalty] at H
    simpa only [improvedTargets,Fin.getElem_fin,one_mul,KLCurvePoint.charge,add_assoc] using H
  · intro β bound T _ _ _ P j w F
    let base := curves.base.value
    let s := max 1 (β/base)
    have pos : 0<base := by norm_num [base,curves,KLCap.value]
    have hs : 1≤s := le_max_left _ _
    have bx : β≤s*base := (div_le_iff₀ pos).1 (le_max_right _ _)
    have hr : 0≤contraction.value := by norm_num [contraction,KLCap.value]
    have hlt : contraction.value<1 := by norm_num [contraction,KLCap.value]
    have K : SpecialFamily curves.special s 1 := by
      apply special_bootstrap curves.special hs hr hlt (special_start hs)
      intro z hz prior
      have M : (max β 0)≤(s*z)*base := by
        have hsb := le_mul_of_one_le_right (by linarith : 0≤s) hz
        exact max_le (bx.trans (mul_le_mul_of_nonneg_right hsb pos.le)) (by positivity)
      exact special_cyclic_step common curves.special (bound.mono (le_max_left _ _)) (le_max_right _ _)
        hs hz hr M prior special
    have R := K T P j w F
    dsimp only [s,base,mul_one,KLCurvePoint.charge] at R
    linarith only [R]

theorem initialKL (all : CommonFamily improvedTargets 1 1) : UniversalKL Kl.R5.stage.cap.value := by
  intro T _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  have H := (all T (klPenalty P) (by simpa using admissible_klPenalty P)).diagonal P
  rw [minimumCost_klPenalty,show klPenalty P P=0 by simp [klPenalty],two_mul,zero_add,zero_add,one_mul] at H
  exact H

end
end MartonPFR.Certificate.R5Common
