import DiffBases.SpillGeometry
import DiffBases.ReplaySoundness

open MeasureTheory Set Real

namespace DiffBases.Certificate

/-- Count the seed orientation, the reverse seed orientation, and the
bulk pairs whose first site lies in the near ball. Outer-site payments
can subsequently come from either baseline estimate. -/
theorem probe_inner_pairs (μ : Measure ℝ) [IsProbabilityMeasure μ] {L r t s M T : ℝ}
    (ht : 0 < t) (hrs : r ≤ s) (hT : 0 ≤ T)
    (hpeak : ∀ x : ℝ, (∫ y, circleWindow L t (x:AddCircle L) y ∂μ) ≤ M)
    (htail : ∀ x ∉ circleBall L 0 r,
      (∫ y in circleBall L 0 r, circleWindow L t (x:AddCircle L) y ∂μ) ≤ μ.real (circleBall L 0 r)*T) :
    let A := circleBall L 0 r
    let B := circleBall L 0 s
    let a := μ.real A
    (∫ x in B, ∫ y, circleWindow L t (x:AddCircle L) y ∂μ ∂μ) ≤
      a*M + a*T*(μ.real (circleBall L 0 (r+t))-a) +
        (μ.real B-a)*(μ.real (circleBall L 0 (s+t))-a) := by
  let A := circleBall L 0 r
  let B := circleBall L 0 s
  let N := B \ A
  let H := circleBall L 0 (r+t)
  let G := circleBall L 0 (s+t)
  let W (p : ℝ×ℝ) := circleWindow L t (p.1:AddCircle L) p.2
  let P (x : ℝ) := ∫ y, W (x,y) ∂μ
  let F (x : ℝ) := ∫ y in A, W (x,y) ∂μ
  let D (x : ℝ) := ∫ y in Aᶜ, W (x,y) ∂μ
  let a := μ.real A
  have hA := circleBall_measurable L 0 r
  have hB := circleBall_measurable L 0 s
  have hG := circleBall_measurable L 0 (s+t)
  have hH := circleBall_measurable L 0 (r+t)
  have hN := hB.diff hA
  have hAB : A ⊆ B := fun _ h ↦ circleBall_zero_iff.mpr ((circleBall_zero_iff.mp h).trans hrs)
  have hAH : A ⊆ H := fun _ h ↦ circleBall_zero_iff.mpr ((circleBall_zero_iff.mp h).trans (by linarith))
  have hAG : A ⊆ G := fun _ h ↦ circleBall_zero_iff.mpr ((circleBall_zero_iff.mp h).trans (by linarith))
  have hI (τ : Measure ℝ) [IsFiniteMeasure τ] : Integrable W (μ.prod τ) :=
    (integrable_const (1:ℝ)).mono' (by dsimp [W,circleWindow,window]; fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ circleWindow_abs_le _ _ _ _)
  have iP : Integrable P μ := (hI μ).integral_prod_left
  have iF : Integrable F μ := (hI (μ.restrict A)).integral_prod_left
  have iD : Integrable D μ := (hI (μ.restrict Aᶜ)).integral_prod_left
  have splitP (x : ℝ) : P x = F x+D x := (integral_add_compl hA ((integrable_const (1:ℝ)).mono'
    (translated_circleWindow_continuous L t (x:AddCircle L)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun _ ↦ circleWindow_abs_le _ _ _ _)))).symm
  have hcore := integral_mono (iP.integrableOn (s:=A)) (integrable_const M) hpeak
  rw [setIntegral_const,smul_eq_mul] at hcore
  have q (x y d : ℝ) (hx : x ∈ circleBall L 0 d) (hy : y ∉ circleBall L 0 (d+t)) :
      W (x,y)=0 := by
    have H := norm_sub_norm_le (y:AddCircle L) (x:AddCircle L)
    rw [norm_sub_rev] at H
    exact circleWindow_off ht (by linarith [circleBall_zero_iff.mp hx,not_le.mp (fun h ↦ hy (circleBall_zero_iff.mpr h))])
  have noSeed (x : ℝ) (hx : x ∉ H) : F x=0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    exact (circleWindow_comm _ _ _ _).trans (q y x r hy hx)
  have far0 : 0 ≤ a*T := mul_nonneg measureReal_nonneg hT
  let C := (H \ A).indicator (fun _ : ℝ ↦ a*T)
  have iC : Integrable C μ := (integrable_const _).indicator (hH.diff hA)
  have cross := integral_mono_ae (iF.integrableOn (s:=N)) iC.integrableOn (by
    filter_upwards [ae_restrict_mem hN] with x hx
    by_cases h : x ∈ H
    · simpa only [C,indicator_of_mem (show x ∈ H \ A from ⟨h,hx.2⟩)] using htail x hx.2
    · simp [C,noSeed x h,show x ∉ H \ A from (fun hh ↦ h hh.1)])
  have cn : ∀ᵐ x ∂μ, 0 ≤ C x := Filter.Eventually.of_forall (fun x ↦ indicator_nonneg (fun _ _ ↦ far0) x)
  have cross' := cross.trans (setIntegral_le_integral iC cn)
  rw [show (∫ x, C x ∂μ)=μ.real (H \ A)*(a*T) by
    unfold C; rw [integral_indicator (hH.diff hA),setIntegral_const,smul_eq_mul],measureReal_sdiff hAH hA] at cross'
  have bulkBound (x : ℝ) (hx : x ∈ N) : D x ≤ μ.real (G \ A) := by
    let J := (G \ A).indicator (fun _ : ℝ ↦ (1:ℝ))
    have iJ : Integrable J μ := (integrable_const _).indicator (hG.diff hA)
    have wi : Integrable (fun y ↦ W (x,y)) μ := (integrable_const (1:ℝ)).mono'
      (translated_circleWindow_continuous L t (x:AddCircle L)).aestronglyMeasurable (Filter.Eventually.of_forall fun _ ↦ circleWindow_abs_le _ _ _ _)
    have comp := integral_mono_ae (wi.integrableOn (s:=Aᶜ)) iJ.integrableOn (by
      filter_upwards [ae_restrict_mem hA.compl] with y hy
      by_cases hg : y ∈ G
      · simpa only [J,indicator_of_mem (show y ∈ G \ A from ⟨hg,hy⟩)] using
          (show W (x,y) ≤ 1 from max_le zero_le_one (sub_le_self _ (by positivity)))
      · simp [J,show y ∉ G \ A from (fun hh ↦ hg hh.1),q x y s hx.1 hg])
    have hn : ∀ᵐ y ∂μ, 0 ≤ J y := Filter.Eventually.of_forall (fun y ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) y)
    exact (comp.trans (setIntegral_le_integral iJ hn)).trans_eq (by unfold J; rw [integral_indicator (hG.diff hA),setIntegral_const,smul_eq_mul,mul_one])
  have bulk := integral_mono_ae (iD.integrableOn (s:=N)) (integrable_const (μ.real (G \ A)))
    ((ae_restrict_mem hN).mono bulkBound)
  rw [setIntegral_const,smul_eq_mul,measureReal_sdiff hAG hA] at bulk
  have massN : μ.real N=μ.real B-a := measureReal_sdiff hAB hA
  rw [massN] at bulk
  have eqN := setIntegral_sdiff (μ:=μ) hA (iP.integrableOn (s:=B)) hAB
  change (∫ x in N, P x ∂μ)=_ at eqN
  simp_rw [splitP] at eqN
  rw [integral_add iF.integrableOn iD.integrableOn] at eqN
  change (∫ x in B, P x ∂μ) ≤ a*M + a*T*(μ.real H-a)+(μ.real B-a)*(μ.real G-a)
  have rest : (∫ x in N, F x ∂μ)+(∫ x in N, D x ∂μ)=(∫ x in B, P x ∂μ)-(∫ x in A, P x ∂μ) := by
    simpa only [splitP] using eqN
  change (∫ x in A, P x ∂μ) ≤ a*M at hcore
  change (∫ x in N, F x ∂μ) ≤ (μ.real H-a)*(a*T) at cross'
  linarith

end DiffBases.Certificate
