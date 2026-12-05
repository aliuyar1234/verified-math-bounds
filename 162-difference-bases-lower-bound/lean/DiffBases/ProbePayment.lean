import DiffBases.ProbeOuter
import DiffBases.BaselinePayment

open MeasureTheory Set Real

namespace DiffBases.Certificate

private theorem fixed_add (a b : ℤ) : decode (a+b)=decode a+decode b := by unfold decode; push_cast; ring
private theorem fixed_sub (a b : ℤ) : decode (a-b)=decode a-decode b := by unfold decode; push_cast; ring
private theorem monotone_d : Monotone decode := by
  intro a b h; unfold decode unit; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
private theorem strict_d : StrictMono decode := by
  intro a b h; unfold decode unit; exact div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

theorem probe_payment {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x=1) {m L R : ℝ} {n : ℕ} (conf : LagConfiguration f m L n) (hn : n=1 ∨ n=2)
    (floor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f z)
    {i : Inputs} (scalar : ScalarBounds i m R n) (C : Candidate i (densityLaw f) L)
    (hm : 0 ≤ m) (_hr : 0 ≤ i.radius) (hδ : (∫ z, (1-cos (trialFrequency*z))*excess f m z) ≤ decode i.deficit)
    (b : Box) (a up v frac mult : ℤ) (ha : 0 ≤ a) (hA : decode a ≤ C.seed.mass) (hv : C.seed.variance ≤ decode v)
    (dom : ProbeDomainFacts i (probeValues i b a up v frac mult)) :
    let q := probeValues i b a up v frac mult
    let B := circleBall L 0 (decode q.radius)
    let ν := (densityLaw f).map (centeredCoordinate L C.center)
    let inner := ∫ x in B, potential ν L (decode q.t) x ∂ν
    let target := 1-2*m+4*m*decode q.t/3
    let charge := decode q.coefficient*decode i.deficit
    target ≤ inner+decode q.baseline*(1-ν.real B)+charge ∧
    (n=2 → target ≤ inner+decode ((q.baseline+1)/2)*(1-ν.real B+ν.real (overlapSet L (decode q.rho)))+charge) := by
  let q := probeValues i b a up v frac mult
  change ProbeDomainFacts i q at dom
  let B := circleBall L 0 (decode q.radius)
  let μ := densityLaw f
  let ν := μ.map (centeredCoordinate L C.center)
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (centeredCoordinate_measurable L C.center).aemeasurable).mpr inferInstance
  have v0 : 0 ≤ C.seed.variance := C.seed.variance_eq.symm ▸ integral_nonneg (fun _ ↦ sq_nonneg _)
  have ⟨hρ,hsize,hfactor⟩ := convolution_parameters q.t a v dom.t_pos ha hA v0 hv
  change 0 < decode q.rho at hρ
  change (decode q.t)^2+C.seed.variance ≤ (decode q.rho)^2 at hsize
  change decode q.factor ≤ C.seed.mass*(decode q.t)^2/(decode q.rho)^2 at hfactor
  have ⟨hη,hsize2,hfactor2⟩ := convolution_parameters q.rho a v ((decoded_pos_iff _).mp hρ) ha hA v0 hv
  change 0 < decode q.eta at hη
  change (decode q.rho)^2+C.seed.variance ≤ (decode q.eta)^2 at hsize2
  change decode q.nextFactor ≤ C.seed.mass*(decode q.rho)^2/(decode q.eta)^2 at hfactor2
  have hsmall : decode q.radius+decode q.t < 199/1000 := by
    have H := dom.shell_lt
    change 2*(q.radius+q.t)<398*unit/1000 at H
    norm_num [unit] at H
    have HH : (2:ℝ)*(q.radius+q.t)<39800000000000 := by exact_mod_cast H
    unfold decode unit; linarith
  have Heta : decode q.eta < 398/1000 := by
    have H := dom.eta_lt
    change q.eta<398*unit/1000 at H
    norm_num [unit] at H
    have HH : (q.eta:ℝ)<39800000000000 := by exact_mod_cast H
    unfold decode unit; linarith
  have ht := (decoded_pos_iff _).mpr dom.t_pos
  have hstep := strict_d dom.rho_lt
  change decode q.rho < decode q.radius at hstep
  have Hlow : 0 ≤ q.low ∧ decode q.low ≤ decode q.radius-decode q.rho ∧
      (n=2 ∨ decode q.low ≤ 397/1000) := by
    have hg : 0 ≤ q.radius-q.rho := by have H := dom.rho_lt; omega
    change 0 ≤ (if i.factor==1 then min (q.radius-q.rho) (15*unit/100) else q.radius-q.rho) ∧ _
    rcases hn with rfl | rfl
    · have hfac : i.factor=1 := scalar.periodFactor
      have low : q.low=min (q.radius-q.rho) (15*unit/100) := by simp [q,probeValues,hfac]
      simp only [hfac,beq_self_eq_true,↓reduceIte]
      rw [low,monotone_d.map_min,fixed_sub]
      exact ⟨le_min hg (by decide),min_le_left _ _,Or.inr ((min_le_right _ _).trans (by norm_num [decode,unit]))⟩
    · have hfac : i.factor=2 := scalar.periodFactor
      have low : q.low=q.radius-q.rho := by simp [q,probeValues,hfac]
      simp only [hfac,show ((2:ℤ)==1)=false by decide, Bool.false_eq_true,↓reduceIte]
      exact ⟨hg,by rw [low,fixed_sub],Or.inl trivial⟩
  have hfmax : decode q.low ≤ 398/1000 := by linarith [Hlow.2.1,hsmall,ht,hρ]
  have h₁ : ∀ z : ℝ, excess f m z ≠ 0 → decode q.low ≤ ‖(z:AddCircle L)‖ →
      (∫ y in Bᶜ, circleWindow L (decode q.rho) (y:AddCircle L) z ∂ν) ≤ decode q.outer := by
    intro z _ hz
    exact (outer_spill_le_potential ν L _ z Bᶜ).trans (probe_outer_bound hf hint hnn hi conf floor scalar C hm hδ hρ hη Heta
      hsize2 hfactor2 dom.far_cost hfmax Hlow.2.2 z hz)
  have hh : decode q.t ≤ 199/1000 := by linarith
  have hrate := probe_lag_charge hnn conf floor ν scalar.angle_eq dom.t_pos hh Hlow.1 hfmax dom.factor_pos dom.t_cost
    dom.low_cost Hlow.2.2 hρ Hlow.2.1 h₁
  exact outer_baseline_payment hf hint hnn hi conf scalar C.seed hm ht (by linarith) (by linarith [conf.period_pos])
    hρ (by linarith) (by linarith [conf.period_pos]) dom.factor_pos hfactor hsize
    (probe_coefficient_pos i q.t q.low q.factor q.outer dom.t_cost).le B (circleBall_measurable _ _ _) hrate hδ

end DiffBases.Certificate
