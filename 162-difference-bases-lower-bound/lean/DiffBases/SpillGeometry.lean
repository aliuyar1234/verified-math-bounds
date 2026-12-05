import DiffBases.ConvolutionCharge

open MeasureTheory Set Real

namespace DiffBases

def circleBall (L : ℝ) (c : AddCircle L) (r : ℝ) : Set ℝ := {x : ℝ | ‖c-(x:AddCircle L)‖ ≤ r}

theorem circleBall_measurable (L : ℝ) (c : AddCircle L) (r : ℝ) : MeasurableSet (circleBall L c r) :=
  measurableSet_le (by fun_prop) measurable_const

theorem circleBall_zero_iff {L s y : ℝ} : y ∈ circleBall L 0 s ↔ ‖(y:AddCircle L)‖ ≤ s := by
  simp [circleBall]

theorem circleWindow_off {L r x : ℝ} {a : AddCircle L} (hr : 0 < r) (h : r ≤ ‖a-(x:AddCircle L)‖) :
    circleWindow L r a x = 0 := max_eq_left (sub_nonpos.mpr ((one_le_div (sq_pos_of_pos hr)).mpr
      (pow_le_pow_left₀ hr.le h 2)))

theorem circleWindow_comm (L r x y : ℝ) : circleWindow L r (x:AddCircle L) y = circleWindow L r (y:AddCircle L) x := by
  unfold circleWindow; rw [norm_sub_rev]

/-- A residual lag with distance at most u only sees outer sites within
u + ρ of the seed center. On that set the parabolic height also decreases. -/
theorem transition_spill (μ : Measure ℝ) [IsFiniteMeasure μ] {L S r ρ u a z : ℝ}
    (hρ : 0 < ρ) (hrS : r ≤ S) (hz : ‖(z:AddCircle L)‖ ≤ u)
    (hu : S-ρ ≤ u) (ha : a ≤ μ.real (circleBall L 0 r)) :
    let O := (circleBall L 0 S)ᶜ
    let h := 1-(max 0 (S-u))^2/ρ^2
    (∫ x in O, circleWindow L ρ (x:AddCircle L) z ∂μ) ≤
      h*min (μ.real (circleBall L (z:AddCircle L) ρ)) (μ.real (circleBall L 0 (u+ρ))-a) := by
  let O := (circleBall L 0 S)ᶜ
  let T := circleBall L (z:AddCircle L) ρ
  let B := circleBall L 0 (u+ρ)
  let A := circleBall L 0 r
  let g := max 0 (S-u)
  let h := 1-g^2/ρ^2
  let W (x : ℝ) := circleWindow L ρ (x:AddCircle L) z
  have hg : 0 ≤ g := le_max_left _ _
  have hgr : g ≤ ρ := max_le hρ.le (by linarith)
  have hh : 0 ≤ h := sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hρ)).mpr (pow_le_pow_left₀ hg hgr 2))
  have hi : Integrable W μ := by
    refine (integrable_const (1:ℝ)).mono' (by dsimp [W,circleWindow,window]; fun_prop) ?_
    exact Filter.Eventually.of_forall (fun _ ↦ circleWindow_abs_le _ _ _ _)
  have hO := (circleBall_measurable L 0 S).compl
  have hT := circleBall_measurable L (z:AddCircle L) ρ
  have hB := circleBall_measurable L 0 (u+ρ)
  have hA := circleBall_measurable L 0 r
  have oh (x : ℝ) (hx : x ∈ O) : S < ‖(x:AddCircle L)‖ := lt_of_not_ge (fun h ↦ hx (circleBall_zero_iff.mpr h))
  have on (x : ℝ) (hx : x ∈ O) : W x ≤ h := by
    have H := norm_sub_norm_le (x:AddCircle L) (z:AddCircle L)
    have hgap : g ≤ ‖(x:AddCircle L)-(z:AddCircle L)‖ := max_le (norm_nonneg _) (by linarith [oh x hx])
    apply max_le hh
    exact sub_le_sub_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ hg hgap 2) (sq_nonneg _)) _
  have off (x : ℝ) (hx : x ∉ T) : W x=0 := by
    change circleWindow L ρ (x:AddCircle L) z=0
    rw [circleWindow_comm]
    exact circleWindow_off hρ (le_of_not_ge hx)
  have located (x : ℝ) (hx : x ∈ O) (ht : x ∈ T) : x ∈ B \ A := by
    have h := norm_sub_norm_le (x:AddCircle L) (z:AddCircle L)
    have hd : ‖(x:AddCircle L)-(z:AddCircle L)‖ ≤ ρ := by rw [norm_sub_rev]; exact ht
    exact ⟨circleBall_zero_iff.mpr (by linarith),fun hin ↦ by linarith [circleBall_zero_iff.mp hin,oh x hx]⟩
  have pay (C : Set ℝ) (hC : MeasurableSet C) (hinc : ∀ x ∈ O, x ∈ T → x ∈ C) :
      (∫ x in O, W x ∂μ) ≤ h*μ.real C := by
    have HI := (integrable_const h (μ:=μ)).indicator hC
    have H := integral_mono_ae (hi.integrableOn (s:=O)) HI.integrableOn (by
      filter_upwards [ae_restrict_mem hO] with x hx
      by_cases hc : x ∈ C
      · simpa [hc] using on x hx
      · simp [hc,off x (fun H ↦ hc (hinc x hx H))])
    have hn : ∀ᵐ x ∂μ, 0 ≤ C.indicator (fun _ ↦ h) x := Filter.Eventually.of_forall
      (fun x ↦ indicator_nonneg (fun _ _ ↦ hh) _)
    have H' := H.trans (setIntegral_le_integral HI hn)
    simpa [integral_indicator hC,smul_eq_mul,mul_comm] using H'
  have hin : A ⊆ B := fun _ h ↦ circleBall_zero_iff.mpr ((circleBall_zero_iff.mp h).trans (by linarith))
  have A1 := pay T hT (fun _ _ h ↦ h)
  have A2 := pay (B \ A) (hB.diff hA) located
  rw [measureReal_sdiff hin hA] at A2
  change _ ≤ h*min (μ.real T) (μ.real B-a)
  rw [mul_min_of_nonneg _ _ hh]
  exact le_min A1 (A2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ha _) hh))

theorem early_spill_zero (μ : Measure ℝ) {L S ρ z : ℝ} (hρ : 0 < ρ)
    (hz : ‖(z:AddCircle L)‖ ≤ S-ρ) :
    (∫ x in (circleBall L 0 S)ᶜ, circleWindow L ρ (x:AddCircle L) z ∂μ)=0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  have hx' : S < ‖(x:AddCircle L)‖ := lt_of_not_ge (fun h ↦ hx (circleBall_zero_iff.mpr h))
  exact circleWindow_off hρ (by linarith [norm_sub_norm_le (x:AddCircle L) (z:AddCircle L)])

end DiffBases
