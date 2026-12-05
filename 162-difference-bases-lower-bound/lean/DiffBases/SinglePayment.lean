import DiffBases.SingleLagRate
import DiffBases.BaselinePayment

open Real MeasureTheory Set

namespace DiffBases.Certificate

private theorem fixed_add (a b : ℤ) : decode (a+b)=decode a+decode b := by unfold decode; push_cast; ring

theorem single_payment {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x=1) {m L R : ℝ} {n : ℕ} (conf : LagConfiguration f m L n) (hn : n=1 ∨ n=2)
    (floor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f z)
    {i : Inputs} (scalar : ScalarBounds i m R n) (C : Candidate i (densityLaw f) L) (bounds : ArcCosts i (densityLaw f) L)
    (hm : 0 ≤ m) (hr : 1/1000 ≤ decode i.radius) (hR : decode i.radius ≤ 39/1000) (hr2 : 0 < mul i.radius i.radius)
    (hδ : (∫ z, (1-cos (trialFrequency*z))*excess f m z) ≤ decode i.deficit)
    (b : Box) (a v : ℤ) (sl : Slope) (ha : 0 ≤ a) (hA : decode a ≤ C.seed.mass) (hv : C.seed.variance ≤ decode v)
    (hph : (∫ x, circleWindow L (decode i.radius) (C.center:AddCircle L) x ∂densityLaw f) ≤ decode b.ph)
    (dom : SingleDomainFacts i b sl (singleValues i b a v sl)) :
    let q := singleValues i b a v sl
    let B := circleBall L 0 (decode sl.radius)
    let ν := (densityLaw f).map (centeredCoordinate L C.center)
    let inner := ∫ x in B, potential ν L (decode i.radius) x ∂ν
    let target := 1-2*m+4*m*decode i.radius/3
    let pay := decode (mulUp i.deficit q.coefficient)
    target ≤ inner+decode q.base*(1-ν.real B)+pay ∧
    (n=2 → target ≤ inner+decode ((q.baseline+1)/2)*(1-ν.real B+ν.real (overlapSet L (decode q.rho)))+pay) := by
  let q := singleValues i b a v sl
  change SingleDomainFacts i b sl q at dom
  let μ := densityLaw f
  let ν := μ.map (centeredCoordinate L C.center)
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (centeredCoordinate_measurable L C.center).aemeasurable).mpr inferInstance
  let r := decode i.radius
  let B := circleBall L 0 (decode sl.radius)
  let target := 1-2*m+4*m*r/3
  let inside := ∫ x in B, potential ν L r x ∂ν
  let charge := decode q.coefficient*decode i.deficit
  let J := overlapSet L (decode q.rho)
  have hB := circleBall_measurable L 0 (decode sl.radius)
  have H := single_rates hf hint hnn hi conf hn floor scalar C bounds hm hr hR hr2 hδ b a v sl ha hA hv dom
  have v0 : 0 ≤ C.seed.variance := C.seed.variance_eq.symm ▸ integral_nonneg (fun _ ↦ sq_nonneg _)
  have hr' : 0 < r := by dsimp [r]; linarith
  obtain ⟨hρ,hsize,hfactor⟩ := convolution_parameters i.radius a v ((decoded_pos_iff _).mp hr') ha hA v0 hv
  change 0 < decode q.rho at hρ
  have hs : 2*decode sl.radius < 398/1000 := by
    have H := dom.shell_lt; norm_num [unit] at H
    have HH : (2:ℝ)*sl.radius < 39800000000000 := by exact_mod_cast H
    unfold decode unit; linarith
  have hρs : decode q.rho < decode sl.radius := div_lt_div_of_pos_right (by exact_mod_cast dom.width) (by norm_num [unit])
  have ht1 : r ≤ 1 := by dsimp [r]; linarith
  have hLt : 1+r ≤ L := by dsimp [r]; linarith [conf.period_pos]
  obtain ⟨full,half⟩ := outer_baseline_payment hf hint hnn hi conf scalar C.seed hm hr' ht1 hLt hρ
    (by linarith) (by linarith [conf.period_pos]) dom.factor_pos hfactor hsize H.1.le B hB H.2 hδ
  have pay : charge ≤ decode (mulUp i.deficit q.coefficient) := by
    simpa only [charge,mul_comm (decode q.coefficient)] using mulUp_sound i.deficit q.coefficient
  change target ≤ inside+decode q.baseline*(1-ν.real B)+charge at full
  constructor
  · rcases le_total q.baseline b.ph with hh | hh
    · change target ≤ inside+decode (min q.baseline b.ph)*(1-ν.real B)+_
      rw [min_eq_left hh]; linarith
    · have he := (decoded_pos_iff _).mpr dom.factor_pos
      have hpot (x : ℝ) : potential ν L r x ≤ decode b.ph := (centered_actual_peak μ C.maximum (x:AddCircle L)).trans hph
      have houter : ∀ᵐ x ∂ν.restrict Bᶜ, decode q.factor*potential ν L r x ≤ decode q.factor*decode b.ph+
          ∫ z, circleWindow L (decode q.rho) (x:AddCircle L) z * excess f m z := by
        filter_upwards with x
        have hn : 0 ≤ ∫ z, circleWindow L (decode q.rho) (x:AddCircle L) z * excess f m z := integral_nonneg_of_ae
          ((excess_nonneg hnn floor).mono fun _ hz ↦ mul_nonneg (le_max_left _ _) hz)
        linarith [mul_le_mul_of_nonneg_left (hpot x) he.le]
      have hpay := residual_charge (ν.restrict Bᶜ) (potential_integrable ν _ L r) (integrable_const (decode b.ph))
        (excess_mass hint hi m).1 he H.1.le houter H.2 hδ
      rw [setIntegral_const,smul_eq_mul,measureReal_compl hB,probReal_univ] at hpay
      have bal := centered_mean_split hf hint hnn hi m L C.center hr' ht1 hLt B hB
      change target = inside+_+_ at bal
      change target ≤ inside+decode (min q.baseline b.ph)*(1-ν.real B)+_
      rw [min_eq_right hh]
      dsimp only [charge] at *; linarith
  · intro hn
    have H' := half hn
    change target ≤ inside+decode ((q.baseline+1)/2)*(1-ν.real B+ν.real J)+charge at H'
    exact H'.trans (add_le_add le_rfl pay)

end DiffBases.Certificate
