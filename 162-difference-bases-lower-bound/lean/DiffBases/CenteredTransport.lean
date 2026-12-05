import DiffBases.ArcLaws
import DiffBases.SeedState
import DiffBases.SpillGeometry

open MeasureTheory Set Real

namespace DiffBases

theorem coordinate_norm (L c x : ℝ) : |centeredCoordinate L c x|=‖(c:AddCircle L)-(x:AddCircle L)‖ := by
  rw [norm_sub_rev,← AddCircle.coe_sub,AddCircle.norm_eq]
  rfl

theorem centered_ball_mass (μ : Measure ℝ) (L c d s : ℝ) :
    (μ.map (centeredCoordinate L c)).real (circleBall L (d:AddCircle L) s)=μ.real (centeredArc L (c+d) s) := by
  simp only [measureReal_def]
  rw [Measure.map_apply (centeredCoordinate_measurable L c) (circleBall_measurable _ _ _)]
  congr 2
  ext x
  change ‖(d:AddCircle L)-(centeredCoordinate L c x:AddCircle L)‖ ≤ s ↔ |centeredCoordinate L (c+d) x| ≤ s
  rw [centeredCoordinate_coe,coordinate_norm,AddCircle.coe_add]
  rw [show (d:AddCircle L)-(↑x-↑c)=↑c+↑d-↑x by abel]

theorem centered_actual_peak (μ : Measure ℝ) {i : Certificate.Inputs} {L c : ℝ}
    (P : Certificate.PeakInputs i μ L (c:AddCircle L)) (d : AddCircle L) :
    (∫ y, circleWindow L (Certificate.decode i.radius) d y ∂μ.map (centeredCoordinate L c)) ≤
      ∫ x, circleWindow L (Certificate.decode i.radius) (c:AddCircle L) x ∂μ := by
  rw [integral_map (centeredCoordinate_measurable L c).aemeasurable (translated_circleWindow_continuous _ _ _).aestronglyMeasurable]
  have E (x : ℝ) : circleWindow L (Certificate.decode i.radius) d (centeredCoordinate L c x) =
      circleWindow L (Certificate.decode i.radius) (d+(c:AddCircle L)) x := by
    unfold circleWindow; rw [centeredCoordinate_coe]; congr 2; abel
  simp_rw [E]
  exact P.maximum _

private theorem sum_shift (q : Poly.Coeffs) (n : ℕ) {θ : ℝ} (k : ℤ) :
    Poly.cosineSum (θ+k*(2*π)) n q = Poly.cosineSum θ n q := by
  induction q generalizing n with
  | nil => rfl
  | cons a t ih =>
    rw [Poly.cosineSum,Poly.cosineSum,ih]
    rw [show (n:ℝ)*(θ+k*(2*π))=n*θ+((n:ℤ)*k:ℤ)*(2*π) by push_cast; ring,cos_add_int_mul_two_pi]

theorem centered_fourier_caps {μ : Measure ℝ} {i : Certificate.Inputs} {L : ℝ} {k : ℤ}
    (hperiod : trialFrequency*L=k*(2*π)) (caps : Certificate.FourierCaps μ i) (c : ℝ) :
    Certificate.FourierCaps (μ.map (centeredCoordinate L c)) i := by
  intro d
  have E (q : Poly.Coeffs) : (∫ y, Poly.cosineSum (trialFrequency*(d-y)) 0 q ∂μ.map (centeredCoordinate L c)) =
      ∫ x, Poly.cosineSum (trialFrequency*((d+c)-x)) 0 q ∂μ := by
    have hc (p : Poly.Coeffs) (n : ℕ) : Continuous (fun y : ℝ ↦ Poly.cosineSum (trialFrequency*(d-y)) n p) := by
      induction p generalizing n with
      | nil => exact continuous_const
      | cons a t ih =>
        exact (continuous_const.mul (continuous_cos.comp (continuous_const.mul (continuous_const.mul (continuous_const.sub continuous_id))))).add (ih _)
    rw [integral_map (centeredCoordinate_measurable L c).aemeasurable (hc q 0).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with x
    let j := round (L⁻¹*(x-c))
    have hx : trialFrequency*(d-centeredCoordinate L c x)=trialFrequency*((d+c)-x)+((j*k:ℤ):ℝ)*(2*π) := by
      change trialFrequency*(d-(x-c-(j:ℝ)*L))=_
      push_cast; linear_combination (j:ℝ)*hperiod
    rw [hx,sum_shift]
  rw [E,E]
  exact caps (d+c)

theorem centered_seed_ball {μ : Measure ℝ} {L c r p : ℝ} (hL : 0 < L)
    (S : SeedState (μ.map (centeredCoordinate L c)) r p) :
    let ν := μ.map (centeredCoordinate L c)
    ν.restrict (circleBall L 0 r)=ENNReal.ofReal S.mass • S.law := by
  rw [S.restrict_eq]
  apply Measure.restrict_congr_set
  have hm := centeredCoordinate_measurable L c
  have h : ∀ᵐ y ∂μ.map (centeredCoordinate L c), |y| ≤ L/2 :=
    (ae_map_iff hm.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).mpr
      (Filter.Eventually.of_forall (centeredCoordinate_abs hL c))
  filter_upwards [h] with y hy
  rw [circleBall_zero_iff,(AddCircle.norm_coe_eq_abs_iff (p:=L) (x:=y) hL.ne').mpr (by simpa [abs_of_pos hL] using hy)]
  apply propext
  change |y| ≤ r ↔ -r ≤ y ∧ y ≤ r
  exact abs_le

end DiffBases
