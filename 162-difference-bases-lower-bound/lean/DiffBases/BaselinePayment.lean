import DiffBases.MeanSplit
import DiffBases.LagConfiguration
import DiffBases.ConvolutionRates
import DiffBases.CenteredTransport

open MeasureTheory Set Real

namespace DiffBases.Certificate

def overlapSet (L ρ : ℝ) := {y : ℝ | L-1-ρ ≤ |y|}

theorem overlapSet_measurable (L ρ : ℝ) : MeasurableSet (overlapSet L ρ) := measurableSet_le measurable_const (by fun_prop)

theorem centered_overlap_mass (μ : Measure ℝ) (L c ρ : ℝ) :
    (μ.map (centeredCoordinate L c)).real (overlapSet L ρ) = μ.real {x : ℝ | L-1-ρ ≤ |centeredCoordinate L c x|} := by
  simp only [measureReal_def,Measure.map_apply (centeredCoordinate_measurable L c) (overlapSet_measurable L ρ)]
  rfl

theorem outer_baseline_payment {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x=1) {m L R : ℝ} {n : ℕ} (conf : LagConfiguration f m L n)
    {i : Inputs} (scalar : ScalarBounds i m R n) {c r p t : ℝ} {ρ e : ℤ}
    (S : SeedState ((densityLaw f).map (centeredCoordinate L c)) r p)
    (hm : 0 ≤ m) (ht : 0 < t) (ht1 : t ≤ 1) (hLt : 1+t ≤ L) (hρ : 0 < decode ρ)
    (hρ1 : decode ρ ≤ 1) (hρL : decode ρ ≤ L/2) (he : 0 < e) (hfraction : decode e ≤ S.mass*t^2/(decode ρ)^2)
    (hsize : t^2+S.variance ≤ (decode ρ)^2) {coef : ℝ} (hcoef : 0 ≤ coef)
    (B : Set ℝ) (hB : MeasurableSet B)
    (rate : ∀ᵐ z ∂volume,
      (1-circleWindow L t 0 z+(∫ y in Bᶜ, circleWindow L (decode ρ) (y:AddCircle L) z ∂(densityLaw f).map (centeredCoordinate L c))/decode e)*excess f m z ≤
        coef*((1-cos (trialFrequency*z))*excess f m z))
    (budget : (∫ z, (1-cos (trialFrequency*z))*excess f m z) ≤ decode i.deficit) :
    let ν := (densityLaw f).map (centeredCoordinate L c)
    let inner := ∫ x in B, potential ν L t x ∂ν
    let h := baselineRate i ρ e
    1-2*m+4*m*t/3 ≤ inner+decode h*(1-ν.real B)+coef*decode i.deficit ∧
    (n=2 → 1-2*m+4*m*t/3 ≤ inner+decode ((h+1)/2)*(1-ν.real B+ν.real (overlapSet L (decode ρ)))+coef*decode i.deficit) := by
  let μ := densityLaw f
  let ν := μ.map (centeredCoordinate L c)
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (centeredCoordinate_measurable L c).aemeasurable).mpr inferInstance
  let h := baselineRate i ρ e
  have he' := (decoded_pos_iff _).mpr he
  have num := baseline_rate_sound i ρ e (by rw [scalar.periodFactor]; positivity) ((decoded_pos_iff _).mp hρ).le he scalar.floor_le
  rw [scalar.periodFactor,Int.cast_natCast] at num
  have H := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<3) he')).mp num
  have full (y : ℝ) : m*(∫ u in Icc (-1:ℝ) 1, circleWindow L (decode ρ) (y:AddCircle L) u) ≤ decode e*decode h := by
    have A := mul_le_mul_of_nonneg_left (baseline_copies hρ hρ1 hρL n conf.baseline (y:AddCircle L)) hm
    change _ ≤ decode e*decode (baselineRate i ρ e)
    linarith
  have mass : ν.real Bᶜ=1-ν.real B := by rw [measureReal_compl hB,probReal_univ]
  constructor
  · have P := outer_payment hf hint hnn hi S ht ht1 hLt hρ hsize he' hfraction hcoef B hB (fun _ ↦ decode h)
      (integrable_const _) (Filter.Eventually.of_forall full) rate budget
    change _ ≤ (∫ x in B, potential ν L t x ∂ν)+(∫ _ in Bᶜ, decode h ∂ν)+coef*decode i.deficit at P
    rw [setIntegral_const,smul_eq_mul,mass] at P
    change _ ≤ (∫ x in B, potential ν L t x ∂ν)+decode h*(1-ν.real B)+coef*decode i.deficit
    linarith
  · intro hn
    let J := overlapSet L (decode ρ)
    let half := decode ((h+1)/2)
    have hJ := overlapSet_measurable L (decode ρ)
    have hhalf := rounded_half h
    change decode h/2 ≤ half at hhalf
    have hFull : 4*n*m*decode ρ ≤ decode h*(3*decode e) := H
    rw [hn] at hFull; norm_num only [Nat.cast_ofNat] at hFull
    have hh : 0 ≤ half := by
      have hh0 : 0 ≤ decode h := by
        exact nonneg_of_mul_nonneg_left (le_trans (by positivity : 0 ≤ (8:ℝ)*m*decode ρ) hFull) (show 0 < 3*decode e by positivity)
      linarith
    let A (y : ℝ) := half+J.indicator (fun _ ↦ half) y
    have iJ := (integrable_const half (μ:=ν)).indicator hJ
    have iA : Integrable A ν := (integrable_const _).add iJ
    have baseline (y : ℝ) : m*(∫ u in Icc (-1:ℝ) 1, circleWindow L (decode ρ) (y:AddCircle L) u) ≤ decode e*A y := by
      by_cases hy : y ∈ J
      · simp only [A,indicator_of_mem hy]
        linarith [full y,mul_le_mul_of_nonneg_left hhalf he'.le]
      · simp only [A,indicator_of_notMem hy,add_zero]
        have hy' : |y| ≤ L-1-decode ρ := le_of_lt (not_le.mp hy)
        have H' := mul_le_mul_of_nonneg_left (baseline_one_outside_overlap hρ hρ1 hy') hm
        linarith [mul_le_mul_of_nonneg_left hhalf he'.le]
    have P := outer_payment hf hint hnn hi S ht ht1 hLt hρ hsize he' hfraction hcoef B hB A iA.integrableOn
      (Filter.Eventually.of_forall baseline) rate budget
    have pay : (∫ y in Bᶜ, A y ∂ν) ≤ half*(1-ν.real B+ν.real J) := by
      unfold A
      rw [integral_add (integrable_const _) iJ.integrableOn,setIntegral_const,smul_eq_mul,mass]
      have h := setIntegral_le_integral (s:=Bᶜ) iJ (Filter.Eventually.of_forall (fun y ↦ indicator_nonneg (fun _ _ ↦ hh) y))
      have exactJ : (∫ y, J.indicator (fun _ ↦ half) y ∂ν)=ν.real J*half := by
        rw [integral_indicator hJ,setIntegral_const,smul_eq_mul]
      rw [exactJ] at h
      linarith
    change _ ≤ (∫ y in B, potential ν L t y ∂ν)+half*(1-ν.real B+ν.real J)+_
    exact P.trans (add_le_add (add_le_add (le_refl _) pay) le_rfl)

end DiffBases.Certificate
