import DiffBases.CenteredTransport
import DiffBases.BranchArcs
import DiffBases.Candidate
import DiffBases.MeanSplit

open Real MeasureTheory Set

namespace DiffBases.Certificate

/-- All translated arc caps and the concentric cap at the true seed center
hold on the same centered law used by the pair and convolution estimates. -/
theorem Candidate.projected_arc {i : Inputs} {μ : Measure ℝ} {L : ℝ} (C : Candidate i μ L)
    (bounds : ArcCosts i μ L) (c : AddCircle L) {s : ℤ} (dom : arcDomain i s=true) :
    ((μ.map (centeredCoordinate L C.center)).real (circleBall L c (decode s))) ≤ decode (arc i s) := by
  obtain ⟨d,rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [centered_ball_mass]
  exact bounds.arc _ _ dom

theorem Candidate.projected_concentric {i : Inputs} {μ : Measure ℝ} [IsFiniteMeasure μ] {L : ℝ}
    (C : Candidate i μ L) (hL : 0 < L) (bounds : ArcCosts i μ L) {a v s : ℤ}
    (dom : arcDomain i s=true) (hrs : i.radius ≤ s) (ha : 0 ≤ a)
    (hA : decode a ≤ C.seed.mass) (hV : C.seed.variance ≤ decode v) :
    (μ.map (centeredCoordinate L C.center)).real (circleBall L 0 (decode s)) ≤ decode (concentric i a v s) := by
  rw [show (0:AddCircle L)=(↑(0:ℝ):AddCircle L) by simp,centered_ball_mass,add_zero]
  have hr : decode i.radius ≤ decode s := div_le_div_of_nonneg_right (by exact_mod_cast hrs) (by norm_num [unit])
  exact physical_concentric C.seed hL hr ha hA hV (bounds.arc _ _ dom) (bounds.cost _ _)

theorem normalized_extra_peak {μ : Measure ℝ} [IsFiniteMeasure μ] {i : Inputs} {L t : ℝ} {k : ℤ}
    (F : FourierCaps μ i) (hp : trialFrequency*L=k*(2*π)) (ht : 0 < t)
    (hK : decode 4136821135643092*t^2 ≤ 1) (c : ℝ) :
    potential μ L t c ≤ decode i.extra := by
  have hw : Integrable (circleWindow L t (c:AddCircle L)) μ := (integrable_const (1:ℝ)).mono'
    (translated_circleWindow_continuous _ _ _).aestronglyMeasurable (Filter.Eventually.of_forall (circleWindow_abs_le _ _ _))
  have hQ := (cosine_int Poly.r3 0 μ (g:=fun x : ℝ ↦ trialFrequency*(c-x)) (by fun_prop)).div_const (Poly.r3.sum:ℝ)
  have H := integral_mono hw hQ (extra_circle_majorant hp ht hK c)
  rw [integral_div] at H
  exact H.trans ((div_le_iff₀ (by norm_num [Poly.r3])).mpr (by linarith [(F c).2]))

theorem potential_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] {L r c : ℝ} :
    potential μ L r c ≤ 1 := by
  have hw : Integrable (circleWindow L r (c:AddCircle L)) μ := (integrable_const (1:ℝ)).mono'
    (translated_circleWindow_continuous _ _ _).aestronglyMeasurable (Filter.Eventually.of_forall (circleWindow_abs_le _ _ _))
  have H := integral_mono hw (integrable_const (1:ℝ)) (fun x ↦ show circleWindow L r (c:AddCircle L) x ≤ 1 from
    max_le zero_le_one (sub_le_self _ (by positivity)))
  simpa [potential] using H

theorem centered_ball_interval {μ : Measure ℝ} {L : ℝ} (hL : 0 < L) (c s : ℝ) :
    let ν := μ.map (centeredCoordinate L c)
    ν.restrict (circleBall L 0 s) = ν.restrict (Icc (-s) s) := by
  apply Measure.restrict_congr_set
  have hm := centeredCoordinate_measurable L c
  have H : ∀ᵐ y ∂μ.map (centeredCoordinate L c), |y| ≤ L/2 :=
    (ae_map_iff hm.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).mpr (Filter.Eventually.of_forall (centeredCoordinate_abs hL c))
  filter_upwards [H] with y hy
  rw [circleBall_zero_iff,(AddCircle.norm_coe_eq_abs_iff (p:=L) (x:=y) hL.ne').mpr (by simpa [abs_of_pos hL] using hy)]
  exact propext (abs_le (a:=y) (b:=s))

end DiffBases.Certificate
