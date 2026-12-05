import Grothendieck.BinnedRule
import Grothendieck.AnalyticRounding

namespace Grothendieck.Harmonic

inductive Row where
  | helper (cs : Array ℚ)
  | angular (p q : ℚ) (negQ : Bool) (shifts : Array ℤ)

def Row.Valid : Row → Prop
  | .helper cs => (Witness.Row.helper cs).Valid
  | .angular p q _ _ => 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1

instance (r : Row) : Decidable r.Valid := by cases r <;> unfold Row.Valid <;> infer_instance

noncomputable def Row.kernel : Row → ℂ → ℂ
  | .helper cs => (Witness.Row.helper cs).kernel
  | .angular p q negQ shifts => gaussianRoundingKernel (Witness.pre p false) (Witness.pre q negQ)
      (binnedRule shifts)

theorem Row.valid_kernel (r : Row) (hr : r.Valid) : RoundingKernel r.kernel := by
  cases r with
  | helper cs => exact (Witness.Row.helper cs).kernel_valid hr
  | angular p q negQ shifts =>
    obtain ⟨hp,hp',hq,hq'⟩ := hr
    exact gaussianRoundingKernel_valid _ _ _ (binnedRule_measurable _) (binnedRule_norm _)
      (fun _ h => Witness.gram_pre h p hp hp' false) (fun _ h => Witness.gram_pre h q hq hq' negQ)

theorem Row.charge (r : Row) (a : Circle) (z : ℂ) : r.kernel (a*z)=a*r.kernel z := by
  cases r with
  | helper cs => exact (Witness.Row.helper cs).kernel_charge a z
  | angular p q negQ shifts =>
    exact gaussianRoundingKernel_charge (A := Witness.pre p false) (B := Witness.pre q negQ)
      (binnedRule_measurable shifts) (fun b x y hx hy => binnedRule_charge _ b x y hx hy)
      (Witness.pre_charge _ _) (Witness.pre_charge _ _) a z

private def row0 : Row := .helper #[(73795625162897775644790599909001663186066278192575882242024726040881/132399576975496111889326593397831066396218968841857042242024726040881), (-16816091393723864911551277224539875861515396877729000000000000000000/132399576975496111889326593397831066396218968841857042242024726040881), (0), (-604973861195628960000000000000000/1916783546720078079044824211327761)]

private def row3 : Row := .helper #[(5045993706973546362204225/11669064696603238932513356929), (-11664018702896265386151152704/11669064696603238932513356929)]

private def row7 : Row := .helper #[(1662867905447046947441571038842463142896082489032895225/2086542676107241770491078725810105157368495146870659209), (-297015435676718477976054023049137698658010426118560000/2086542676107241770491078725810105157368495146870659209), (0), (-261472787664968403591101584/4307413505485860819965996809)]

private def row8 : Row := .helper #[(617014435770490625667083056818018536738336570970301456/11115030877389454326899171758119472017407028729447415225), (-10166775680348554953731665372249294621195746902245638144/11115030877389454326899171758119472017407028729447415225), (0), (0), (0), (0), (0), (0), (-36721542457689296777894025/1232218754470805099123309209)]

private def row9 : Row := .helper #[(27973743458480083895595101335055386891028217113640000/144525346876672676077034637112536623274270274855585969), (-112672471123804306918622737773742081193601447401394225/144525346876672676077034637112536623274270274855585969), (0), (0), (0), (0), (0), (0), (-9825463938061078859489344/366068614346251710344213569)]

private def row12 : Row := .helper #[(193/200), (0), (0), (0), (0), (0), (0), (0), (0), (0), (7/200)]

private def row13 : Row := .helper #[(193/200), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (7/200)]

private def row14 : Row := .helper #[(193/200), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (7/200)]

private def row17 : Row := .helper #[(0), (-13916901951/20000000000), (6083098049/20000000000)]

private def row18 : Row := .helper #[(0), (-51912309499/100000000000), (48087690501/100000000000)]

private def row19 : Row := .helper #[(0), (-40817101057/50000000000), (9182898943/50000000000)]

private def row20 : Row := .helper #[(0), (-18031661289/20000000000), (1968338711/20000000000)]

private def row21 : Row := .angular (114/125) (3/250) false shifts21

private def row22 : Row := .angular (114/125) (3/250) false shifts22

private def row23 : Row := .angular (3/40) (1/40) true shifts23

private def row25 : Row := .angular (114/125) (3/250) false shifts25

private def row26 : Row := .angular (114/125) (3/250) false shifts26

def rows : Fin 17 → Row := ![row0, row3, row7, row8, row9, row12, row13, row14, row17, row18, row19, row20, row21, row22, row23, row25, row26]
private def units : Fin 17 → ℚ := ![130630882, 12863778, 1090568659, 90185347, 52958945, 27090733, 12181797, 6528273, 69248342, 7256820, 33514073, 69764762, 136159403382, 419968545941, 155892414103, 113900163668, 172476680496]
def weight (i : Fin 17) : ℚ := units i / 1000000000001

theorem rows_valid (i : Fin 17) : (rows i).Valid := by fin_cases i <;> decide +kernel

theorem nonneg_weight (i : Fin 17) : 0 ≤ weight i := by fin_cases i <;> decide +kernel

private theorem sum_weight : ∑ i, weight i = 1 := by decide +kernel

noncomputable def kernel (z : ℂ) : ℂ := ∑ i, (weight i : ℂ) * (rows i).kernel z

theorem kernel_valid : RoundingKernel kernel := by
  have hh : RoundingKernel (fun z => ∑ i : Fin 17, ((weight i : ℝ) : ℂ)*(rows i).kernel z) :=
    RoundingKernel.mixture (fun i => (rows i).kernel) (fun i => (weight i : ℝ)) (fun i => by exact_mod_cast nonneg_weight i)
      (by exact_mod_cast sum_weight) (fun i => (rows i).valid_kernel (rows_valid i))
  intro m n M X hX S hS
  simpa only [kernel,Complex.ofReal_ratCast] using hh M X hX S hS

theorem kernel_charge (a : Circle) (z : ℂ) : kernel (a*z) = a*kernel z := by
  simp only [kernel, Row.charge,Finset.mul_sum,mul_left_comm]

noncomputable def Row.continuation : Row → ℂ → ℂ
  | .helper cs => (Witness.Row.helper cs).continuation
  | .angular p q negQ shifts => fun z => densityKernel (binnedRule shifts)
      (Witness.cellCov p false z) (Witness.cellCov q negQ z)

theorem Row.continuation_analytic (r : Row) (hr : r.Valid) :
    AnalyticOnNhd ℂ r.continuation (Metric.ball 0 1) := by
  cases r with
  | helper cs => exact (Witness.Row.helper cs).continuation_analytic hr
  | angular p q negQ shifts =>
    obtain ⟨hp,hp',hq,hq'⟩ := hr
    have dd (t : ℚ) (s : Bool) : Differentiable ℂ (Witness.cellCov t s) := by
      cases s <;> unfold Witness.cellCov Witness.signed <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    apply (densityKernel_analytic (binnedRule_measurable shifts) (binnedRule_norm shifts)
      (dd p false) (dd q negQ)).mono
    intro z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    exact ⟨(Complex.abs_re_le_norm _).trans_lt (Witness.cellCov_lt hp hp' false hz),
      (Complex.abs_re_le_norm _).trans_lt (Witness.cellCov_lt hq hq' negQ hz)⟩

theorem Row.continuation_real (r : Row) (hr : r.Valid) (t : ℝ) (ht : |t|<1) :
    r.kernel (t:ℂ)=r.continuation (t:ℂ) := by
  have hn : ‖(t : ℂ)‖ < 1 := by simpa using ht
  cases r with
  | helper cs => exact (Witness.Row.helper cs).continuation_real hr t ht
  | angular p q negQ shifts =>
    obtain ⟨hp,hp',hq,hq'⟩ := hr
    let val (j : ℚ) (s : Bool) := Witness.signed s (t*(1-(j : ℝ)-(j : ℝ)*t^2))
    have ev (j : ℚ) (s : Bool) : Witness.cellCov j s (t : ℂ) = (val j s : ℂ) := by
      cases s <;> simp [val,Witness.cellCov,Witness.signed]
    have ep (j : ℚ) (s : Bool) : Witness.pre j s (t : ℂ) = (val j s : ℂ) := by
      cases s <;> simp [val,Witness.pre,Witness.signed,pow_two]
    simp only [Row.continuation,Row.kernel]
    rw [ev,ev]
    apply gaussianRoundingKernel_eq_density (binnedRule_measurable shifts)
    · simpa only [ev,Complex.norm_real,Real.norm_eq_abs] using Witness.cellCov_lt hp hp' false hn
    · simpa only [ev,Complex.norm_real,Real.norm_eq_abs] using Witness.cellCov_lt hq hq' negQ hn
    · exact ep p false
    · exact ep q negQ

noncomputable def continuation (z : ℂ) : ℂ := ∑ i, (weight i : ℂ) * (rows i).continuation z

theorem continuation_analytic : AnalyticOnNhd ℂ continuation (Metric.ball 0 1) := by
  have h := Finset.analyticOnNhd_sum (f := fun i z => (weight i : ℂ)*(rows i).continuation z) Finset.univ
    (fun i _ => analyticOnNhd_const.mul ((rows i).continuation_analytic (rows_valid i)))
  have he : continuation = ∑ i, fun z => (weight i : ℂ)*(rows i).continuation z := by
    funext z
    simp [continuation]
  exact he ▸ h

theorem continuation_real (t : ℝ) (ht : |t|<1) : kernel (t:ℂ) = continuation (t:ℂ) :=
  Finset.sum_congr rfl fun i _ => congrArg ((weight i : ℂ)*·) ((rows i).continuation_real (rows_valid i) t ht)

noncomputable def rounding : AnalyticRounding :=
  ⟨kernel,continuation,kernel_valid,kernel_charge,continuation_analytic,continuation_real⟩

theorem comparison_of_contracted_gain (hpay : 1 ≤ (candidate : ℝ)*rounding.contractedGain) :
    IsGrothendieckBound (candidate : ℝ) ∧ complexGrothendieckConstant ≤ candidate ∧
      complexGrothendieckConstant < haagerupGamma⁻¹ := rounding.comparison_of_contracted_gain hpay

end Grothendieck.Harmonic
