import MartonPFR.KLStages
import MartonPFR.R5Curves
import MartonPFR.Marton

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

open scoped Pointwise

def originsKl : Array CurveOrigin := #[.common 1, .common 2, .common 5, .common 6, .common 7, .common 8, .common 9, .common 11, .common 12, .common 13, .common 15, .common 17, .common 19, .common 20, .common 23, .common 25, .common 27, .common 28, .common 29, .common 32, .common 38, .common 40]
theorem curveCheckKl : ∀ j : Fin Kl.R5.stage.points.size,
    (originsKl[j.val]?.getD default).check curves Kl.R5.stage.cap Kl.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKl (h : UniversalKL Kl.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Kl.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Kl.R5.applyStage P h (Kl.R5.stage.curvesLicensed curves originsKl (curveCheckKl) c h P)

def originsKlstep0 : Array CurveOrigin := #[.common 1, .common 2, .common 5, .common 6, .common 7, .common 8, .common 9, .common 11, .common 12, .common 13, .common 15, .common 17, .common 19, .common 20, .common 23, .common 27, .common 28, .common 29, .common 32, .common 40, .common 41]
theorem curveCheckKlstep0 : ∀ j : Fin Klstep0.R5.stage.points.size,
    (originsKlstep0[j.val]?.getD default).check curves Klstep0.R5.stage.cap Klstep0.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep0 (h : UniversalKL Klstep0.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep0.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep0.R5.applyStage P h (Klstep0.R5.stage.curvesLicensed curves originsKlstep0 (curveCheckKlstep0) c h P)

def originsKlstep1 : Array CurveOrigin := #[.common 1, .common 2, .common 5, .common 6, .common 7, .common 8, .common 9, .common 12, .common 13, .common 15, .common 17, .common 41, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 44, .special 46, .special 51, .special 54, .special 55]
theorem curveCheckKlstep1 : ∀ j : Fin Klstep1.R5.stage.points.size,
    (originsKlstep1[j.val]?.getD default).check curves Klstep1.R5.stage.cap Klstep1.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep1 (h : UniversalKL Klstep1.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep1.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep1.R5.applyStage P h (Klstep1.R5.stage.curvesLicensed curves originsKlstep1 (curveCheckKlstep1) c h P)

def originsKlstep2 : Array CurveOrigin := #[.common 1, .common 2, .common 7, .common 41, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 43, .special 44, .special 45, .special 46, .special 48, .special 51, .special 54, .special 55]
theorem curveCheckKlstep2 : ∀ j : Fin Klstep2.R5.stage.points.size,
    (originsKlstep2[j.val]?.getD default).check curves Klstep2.R5.stage.cap Klstep2.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep2 (h : UniversalKL Klstep2.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep2.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep2.R5.applyStage P h (Klstep2.R5.stage.curvesLicensed curves originsKlstep2 (curveCheckKlstep2) c h P)

def originsKlstep3 : Array CurveOrigin := #[.common 1, .common 2, .common 41, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 51, .special 54, .special 55]
theorem curveCheckKlstep3 : ∀ j : Fin Klstep3.R5.stage.points.size,
    (originsKlstep3[j.val]?.getD default).check curves Klstep3.R5.stage.cap Klstep3.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep3 (h : UniversalKL Klstep3.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep3.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep3.R5.applyStage P h (Klstep3.R5.stage.curvesLicensed curves originsKlstep3 (curveCheckKlstep3) c h P)

def originsKlstep4 : Array CurveOrigin := #[.common 1, .common 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 51, .special 54, .special 55]
theorem curveCheckKlstep4 : ∀ j : Fin Klstep4.R5.stage.points.size,
    (originsKlstep4[j.val]?.getD default).check curves Klstep4.R5.stage.cap Klstep4.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep4 (h : UniversalKL Klstep4.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep4.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep4.R5.applyStage P h (Klstep4.R5.stage.curvesLicensed curves originsKlstep4 (curveCheckKlstep4) c h P)

def originsKlstep5 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep5 : ∀ j : Fin Klstep5.R5.stage.points.size,
    (originsKlstep5[j.val]?.getD default).check curves Klstep5.R5.stage.cap Klstep5.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep5 (h : UniversalKL Klstep5.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep5.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep5.R5.applyStage P h (Klstep5.R5.stage.curvesLicensed curves originsKlstep5 (curveCheckKlstep5) c h P)

def originsKlstep6 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep6 : ∀ j : Fin Klstep6.R5.stage.points.size,
    (originsKlstep6[j.val]?.getD default).check curves Klstep6.R5.stage.cap Klstep6.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep6 (h : UniversalKL Klstep6.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep6.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep6.R5.applyStage P h (Klstep6.R5.stage.curvesLicensed curves originsKlstep6 (curveCheckKlstep6) c h P)

def originsKlstep7 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep7 : ∀ j : Fin Klstep7.R5.stage.points.size,
    (originsKlstep7[j.val]?.getD default).check curves Klstep7.R5.stage.cap Klstep7.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep7 (h : UniversalKL Klstep7.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep7.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep7.R5.applyStage P h (Klstep7.R5.stage.curvesLicensed curves originsKlstep7 (curveCheckKlstep7) c h P)

def originsKlstep8 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep8 : ∀ j : Fin Klstep8.R5.stage.points.size,
    (originsKlstep8[j.val]?.getD default).check curves Klstep8.R5.stage.cap Klstep8.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep8 (h : UniversalKL Klstep8.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep8.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep8.R5.applyStage P h (Klstep8.R5.stage.curvesLicensed curves originsKlstep8 (curveCheckKlstep8) c h P)

def originsKlstep9 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep9 : ∀ j : Fin Klstep9.R5.stage.points.size,
    (originsKlstep9[j.val]?.getD default).check curves Klstep9.R5.stage.cap Klstep9.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep9 (h : UniversalKL Klstep9.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep9.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep9.R5.applyStage P h (Klstep9.R5.stage.curvesLicensed curves originsKlstep9 (curveCheckKlstep9) c h P)

def originsKlstep10 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep10 : ∀ j : Fin Klstep10.R5.stage.points.size,
    (originsKlstep10[j.val]?.getD default).check curves Klstep10.R5.stage.cap Klstep10.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep10 (h : UniversalKL Klstep10.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep10.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep10.R5.applyStage P h (Klstep10.R5.stage.curvesLicensed curves originsKlstep10 (curveCheckKlstep10) c h P)

def originsKlstep11 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep11 : ∀ j : Fin Klstep11.R5.stage.points.size,
    (originsKlstep11[j.val]?.getD default).check curves Klstep11.R5.stage.cap Klstep11.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep11 (h : UniversalKL Klstep11.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep11.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep11.R5.applyStage P h (Klstep11.R5.stage.curvesLicensed curves originsKlstep11 (curveCheckKlstep11) c h P)

def originsKlstep12 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep12 : ∀ j : Fin Klstep12.R5.stage.points.size,
    (originsKlstep12[j.val]?.getD default).check curves Klstep12.R5.stage.cap Klstep12.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep12 (h : UniversalKL Klstep12.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep12.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep12.R5.applyStage P h (Klstep12.R5.stage.curvesLicensed curves originsKlstep12 (curveCheckKlstep12) c h P)

def originsKlstep13 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep13 : ∀ j : Fin Klstep13.R5.stage.points.size,
    (originsKlstep13[j.val]?.getD default).check curves Klstep13.R5.stage.cap Klstep13.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep13 (h : UniversalKL Klstep13.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep13.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep13.R5.applyStage P h (Klstep13.R5.stage.curvesLicensed curves originsKlstep13 (curveCheckKlstep13) c h P)

def originsKlstep14 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep14 : ∀ j : Fin Klstep14.R5.stage.points.size,
    (originsKlstep14[j.val]?.getD default).check curves Klstep14.R5.stage.cap Klstep14.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep14 (h : UniversalKL Klstep14.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep14.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep14.R5.applyStage P h (Klstep14.R5.stage.curvesLicensed curves originsKlstep14 (curveCheckKlstep14) c h P)

def originsKlstep15 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep15 : ∀ j : Fin Klstep15.R5.stage.points.size,
    (originsKlstep15[j.val]?.getD default).check curves Klstep15.R5.stage.cap Klstep15.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep15 (h : UniversalKL Klstep15.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep15.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep15.R5.applyStage P h (Klstep15.R5.stage.curvesLicensed curves originsKlstep15 (curveCheckKlstep15) c h P)

def originsKlstep16 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep16 : ∀ j : Fin Klstep16.R5.stage.points.size,
    (originsKlstep16[j.val]?.getD default).check curves Klstep16.R5.stage.cap Klstep16.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep16 (h : UniversalKL Klstep16.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep16.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep16.R5.applyStage P h (Klstep16.R5.stage.curvesLicensed curves originsKlstep16 (curveCheckKlstep16) c h P)

def originsKlstep17 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep17 : ∀ j : Fin Klstep17.R5.stage.points.size,
    (originsKlstep17[j.val]?.getD default).check curves Klstep17.R5.stage.cap Klstep17.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep17 (h : UniversalKL Klstep17.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep17.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep17.R5.applyStage P h (Klstep17.R5.stage.curvesLicensed curves originsKlstep17 (curveCheckKlstep17) c h P)

def originsKlstep18 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep18 : ∀ j : Fin Klstep18.R5.stage.points.size,
    (originsKlstep18[j.val]?.getD default).check curves Klstep18.R5.stage.cap Klstep18.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep18 (h : UniversalKL Klstep18.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep18.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep18.R5.applyStage P h (Klstep18.R5.stage.curvesLicensed curves originsKlstep18 (curveCheckKlstep18) c h P)

def originsKlstep19 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep19 : ∀ j : Fin Klstep19.R5.stage.points.size,
    (originsKlstep19[j.val]?.getD default).check curves Klstep19.R5.stage.cap Klstep19.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep19 (h : UniversalKL Klstep19.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep19.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep19.R5.applyStage P h (Klstep19.R5.stage.curvesLicensed curves originsKlstep19 (curveCheckKlstep19) c h P)

def originsKlstep20 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep20 : ∀ j : Fin Klstep20.R5.stage.points.size,
    (originsKlstep20[j.val]?.getD default).check curves Klstep20.R5.stage.cap Klstep20.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep20 (h : UniversalKL Klstep20.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep20.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep20.R5.applyStage P h (Klstep20.R5.stage.curvesLicensed curves originsKlstep20 (curveCheckKlstep20) c h P)

def originsKlstep21 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep21 : ∀ j : Fin Klstep21.R5.stage.points.size,
    (originsKlstep21[j.val]?.getD default).check curves Klstep21.R5.stage.cap Klstep21.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep21 (h : UniversalKL Klstep21.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep21.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep21.R5.applyStage P h (Klstep21.R5.stage.curvesLicensed curves originsKlstep21 (curveCheckKlstep21) c h P)

def originsKlstep22 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep22 : ∀ j : Fin Klstep22.R5.stage.points.size,
    (originsKlstep22[j.val]?.getD default).check curves Klstep22.R5.stage.cap Klstep22.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep22 (h : UniversalKL Klstep22.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep22.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep22.R5.applyStage P h (Klstep22.R5.stage.curvesLicensed curves originsKlstep22 (curveCheckKlstep22) c h P)

def originsKlstep23 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep23 : ∀ j : Fin Klstep23.R5.stage.points.size,
    (originsKlstep23[j.val]?.getD default).check curves Klstep23.R5.stage.cap Klstep23.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep23 (h : UniversalKL Klstep23.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep23.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep23.R5.applyStage P h (Klstep23.R5.stage.curvesLicensed curves originsKlstep23 (curveCheckKlstep23) c h P)

def originsKlstep24 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep24 : ∀ j : Fin Klstep24.R5.stage.points.size,
    (originsKlstep24[j.val]?.getD default).check curves Klstep24.R5.stage.cap Klstep24.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep24 (h : UniversalKL Klstep24.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep24.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep24.R5.applyStage P h (Klstep24.R5.stage.curvesLicensed curves originsKlstep24 (curveCheckKlstep24) c h P)

def originsKlstep25 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep25 : ∀ j : Fin Klstep25.R5.stage.points.size,
    (originsKlstep25[j.val]?.getD default).check curves Klstep25.R5.stage.cap Klstep25.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep25 (h : UniversalKL Klstep25.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep25.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep25.R5.applyStage P h (Klstep25.R5.stage.curvesLicensed curves originsKlstep25 (curveCheckKlstep25) c h P)

def originsKlstep26 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep26 : ∀ j : Fin Klstep26.R5.stage.points.size,
    (originsKlstep26[j.val]?.getD default).check curves Klstep26.R5.stage.cap Klstep26.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep26 (h : UniversalKL Klstep26.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep26.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep26.R5.applyStage P h (Klstep26.R5.stage.curvesLicensed curves originsKlstep26 (curveCheckKlstep26) c h P)

def originsKlstep27 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep27 : ∀ j : Fin Klstep27.R5.stage.points.size,
    (originsKlstep27[j.val]?.getD default).check curves Klstep27.R5.stage.cap Klstep27.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep27 (h : UniversalKL Klstep27.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep27.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep27.R5.applyStage P h (Klstep27.R5.stage.curvesLicensed curves originsKlstep27 (curveCheckKlstep27) c h P)

def originsKlstep28 : Array CurveOrigin := #[.special 1, .special 2, .special 7, .special 9, .special 12, .special 13, .special 15, .special 17, .special 19, .special 20, .special 23, .special 27, .special 28, .special 32, .special 40, .special 41, .special 43, .special 44, .special 45, .special 46, .special 48, .special 49, .special 50, .special 51, .special 54, .special 55]
theorem curveCheckKlstep28 : ∀ j : Fin Klstep28.R5.stage.points.size,
    (originsKlstep28[j.val]?.getD default).check curves Klstep28.R5.stage.cap Klstep28.R5.stage.points[j] = true := by
  decide +kernel

theorem advanceKlstep28 (h : UniversalKL Klstep28.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep28.R5.stage.result.value := by
  intro G _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact Klstep28.R5.applyStage P h (Klstep28.R5.stage.curvesLicensed curves originsKlstep28 (curveCheckKlstep28) c h P)

theorem milestone_of_bootstraps (initial : UniversalKL Kl.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL Klstep9.R5.stage.result.value := by
  have h₀ := advanceKl initial c
  have s0 := advanceKlstep0 (h₀.mono (KLCap.mono (a := Kl.R5.stage.result) (b := Klstep0.R5.stage.cap) (by decide +kernel))) c
  have s1 := advanceKlstep1 (s0.mono (KLCap.mono (a := Klstep0.R5.stage.result) (b := Klstep1.R5.stage.cap) (by decide +kernel))) c
  have s2 := advanceKlstep2 (s1.mono (KLCap.mono (a := Klstep1.R5.stage.result) (b := Klstep2.R5.stage.cap) (by decide +kernel))) c
  have s3 := advanceKlstep3 (s2.mono (KLCap.mono (a := Klstep2.R5.stage.result) (b := Klstep3.R5.stage.cap) (by decide +kernel))) c
  have s4 := advanceKlstep4 (s3.mono (KLCap.mono (a := Klstep3.R5.stage.result) (b := Klstep4.R5.stage.cap) (by decide +kernel))) c
  have s5 := advanceKlstep5 (s4.mono (KLCap.mono (a := Klstep4.R5.stage.result) (b := Klstep5.R5.stage.cap) (by decide +kernel))) c
  have s6 := advanceKlstep6 (s5.mono (KLCap.mono (a := Klstep5.R5.stage.result) (b := Klstep6.R5.stage.cap) (by decide +kernel))) c
  have s7 := advanceKlstep7 (s6.mono (KLCap.mono (a := Klstep6.R5.stage.result) (b := Klstep7.R5.stage.cap) (by decide +kernel))) c
  have s8 := advanceKlstep8 (s7.mono (KLCap.mono (a := Klstep7.R5.stage.result) (b := Klstep8.R5.stage.cap) (by decide +kernel))) c
  have s9 := advanceKlstep9 (s8.mono (KLCap.mono (a := Klstep8.R5.stage.result) (b := Klstep9.R5.stage.cap) (by decide +kernel))) c
  exact s9

theorem milestone_lt_four : Klstep9.R5.stage.result.value < 4 := by
  have cmp : Klstep9.R5.stage.result.rat < 4 := by decide +kernel
  have H : (Klstep9.R5.stage.result.rat:ℝ) < 4 := by exact_mod_cast cmp
  simpa [KLCap.rat,KLCap.value] using H

theorem kl_of_bootstraps (initial : UniversalKL Kl.R5.stage.cap.value) (c : curves.Licensed) :
    UniversalKL klExponent := by
  have s9 := milestone_of_bootstraps initial c
  have s10 := advanceKlstep10 (s9.mono (KLCap.mono (a := Klstep9.R5.stage.result) (b := Klstep10.R5.stage.cap) (by decide +kernel))) c
  have s11 := advanceKlstep11 (s10.mono (KLCap.mono (a := Klstep10.R5.stage.result) (b := Klstep11.R5.stage.cap) (by decide +kernel))) c
  have s12 := advanceKlstep12 (s11.mono (KLCap.mono (a := Klstep11.R5.stage.result) (b := Klstep12.R5.stage.cap) (by decide +kernel))) c
  have s13 := advanceKlstep13 (s12.mono (KLCap.mono (a := Klstep12.R5.stage.result) (b := Klstep13.R5.stage.cap) (by decide +kernel))) c
  have s14 := advanceKlstep14 (s13.mono (KLCap.mono (a := Klstep13.R5.stage.result) (b := Klstep14.R5.stage.cap) (by decide +kernel))) c
  have s15 := advanceKlstep15 (s14.mono (KLCap.mono (a := Klstep14.R5.stage.result) (b := Klstep15.R5.stage.cap) (by decide +kernel))) c
  have s16 := advanceKlstep16 (s15.mono (KLCap.mono (a := Klstep15.R5.stage.result) (b := Klstep16.R5.stage.cap) (by decide +kernel))) c
  have s17 := advanceKlstep17 (s16.mono (KLCap.mono (a := Klstep16.R5.stage.result) (b := Klstep17.R5.stage.cap) (by decide +kernel))) c
  have s18 := advanceKlstep18 (s17.mono (KLCap.mono (a := Klstep17.R5.stage.result) (b := Klstep18.R5.stage.cap) (by decide +kernel))) c
  have s19 := advanceKlstep19 (s18.mono (KLCap.mono (a := Klstep18.R5.stage.result) (b := Klstep19.R5.stage.cap) (by decide +kernel))) c
  have s20 := advanceKlstep20 (s19.mono (KLCap.mono (a := Klstep19.R5.stage.result) (b := Klstep20.R5.stage.cap) (by decide +kernel))) c
  have s21 := advanceKlstep21 (s20.mono (KLCap.mono (a := Klstep20.R5.stage.result) (b := Klstep21.R5.stage.cap) (by decide +kernel))) c
  have s22 := advanceKlstep22 (s21.mono (KLCap.mono (a := Klstep21.R5.stage.result) (b := Klstep22.R5.stage.cap) (by decide +kernel))) c
  have s23 := advanceKlstep23 (s22.mono (KLCap.mono (a := Klstep22.R5.stage.result) (b := Klstep23.R5.stage.cap) (by decide +kernel))) c
  have s24 := advanceKlstep24 (s23.mono (KLCap.mono (a := Klstep23.R5.stage.result) (b := Klstep24.R5.stage.cap) (by decide +kernel))) c
  have s25 := advanceKlstep25 (s24.mono (KLCap.mono (a := Klstep24.R5.stage.result) (b := Klstep25.R5.stage.cap) (by decide +kernel))) c
  have s26 := advanceKlstep26 (s25.mono (KLCap.mono (a := Klstep25.R5.stage.result) (b := Klstep26.R5.stage.cap) (by decide +kernel))) c
  have s27 := advanceKlstep27 (s26.mono (KLCap.mono (a := Klstep26.R5.stage.result) (b := Klstep27.R5.stage.cap) (by decide +kernel))) c
  have s28 := advanceKlstep28 (s27.mono (KLCap.mono (a := Klstep27.R5.stage.result) (b := Klstep28.R5.stage.cap) (by decide +kernel))) c
  apply s28.mono
  change _ ≤ (⟨249880397,62500000⟩ : KLCap).value
  exact KLCap.mono (by decide +kernel)

theorem covering_of_bootstraps (initial : UniversalKL Kl.R5.stage.cap.value) (c : curves.Licensed)
    (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty) :
    ∃ (H : AddSubgroup (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧ A ⊆ T + points H ∧
      (T.card : ℝ) ≤ 2 * (((A + A).card : ℝ) / A.card) ^ coveringExponent :=
  covering_below_five_of_kl n (kl_of_bootstraps initial c _) A hA

end MartonPFR.Certificate.R5KL
