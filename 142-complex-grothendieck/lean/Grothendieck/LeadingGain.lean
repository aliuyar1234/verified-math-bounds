import Grothendieck.LeadingFormula
import Grothendieck.LeadingDots
import Grothendieck.CoefficientEnclosures
import Grothendieck.RadialRecurrence
import Mathlib.Analysis.Real.Pi.Bounds

open scoped Real

namespace Grothendieck.Harmonic

theorem mixture_taylor (n : ℕ) :
    taylorCoefficient continuation n=∑ i, (weight i:ℂ)*taylorCoefficient (rows i).continuation n := by
  unfold taylorCoefficient continuation
  rw [iteratedDeriv_fun_sum,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [iteratedDeriv_const_mul_field]
    ring
  · intro i _
    have ha := (rows i).continuation_analytic (rows_valid i) 0 (by simp : (0:ℂ)∈Metric.ball 0 1)
    exact contDiffAt_const.mul ha.contDiffAt

namespace Leading

private def piBox : Enclosure := ⟨314159265358979323846/10^20,1/10^20⟩

private theorem pi_contains : piBox.Contains π := by
  have hh := Real.pi_lt_d20
  have hl := Real.pi_gt_d20
  unfold Enclosure.Contains piBox
  norm_num
  rw [abs_le]
  constructor <;> linarith

private def helperBox (cs : Array ℚ) : Enclosure :=
  (Enclosure.exactValue (cs[0]?.getD 0/4)).times piBox

private theorem helper_correct (cs : Array ℚ) :
    (helperBox cs).ContainsComplex (taylorCoefficient (Row.helper cs).continuation 1) := by
  rw [helper_leading]
  have h := Enclosure.complex_scale (cs[0]?.getD 0/4)
    (show piBox.ContainsComplex (π:ℂ) from ⟨π,rfl,pi_contains⟩)
  convert! h using 1
  push_cast
  ring

private def angularBox (p q : ℚ) (negQ : Bool) (v : Bool → ℤ) : Enclosure :=
  let z := box (v true)
  let w := box (v false)
  ((Enclosure.exactValue (1-p)).times (z.times z)).plus
    ((Enclosure.exactValue (if negQ then -(1-q) else 1-q)).times (w.times w))

private theorem angular_correct (p q : ℚ) (negQ : Bool) (s : Array ℤ) (v : Bool → ℤ)
    (hv : ∀ m : Bool, (box (v m)).Contains (binProjection s 0 (axis m) 0 (axis (!m)))) :
    (angularBox p q negQ v).ContainsComplex (taylorCoefficient (Row.angular p q negQ s).continuation 1) := by
  have hz : (box (v true)).Contains (binProjection s 0 1 0 0) := hv true
  have hw : (box (v false)).Contains (binProjection s 0 0 0 1) := hv false
  let c := if negQ then -(1-q) else 1-q
  have he := Enclosure.plus_contains
    (Enclosure.times_contains (Enclosure.exact_contains (1-p)) (Enclosure.times_contains hz hz))
    (Enclosure.times_contains (Enclosure.exact_contains c) (Enclosure.times_contains hw hw))
  refine ⟨_,?_,he⟩
  rw [angular_leading,binnedRule_energy,binnedRule_energy]
  dsimp only [c]
  cases negQ <;> simp [pow_two]

private def centers (i : Fin 17) : Bool → ℤ :=
  if i.val=12 then dot21 else if i.val=13 then dot22 else if i.val=14 then dot23 else
    if i.val=15 then dot25 else dot26

private def rowBox (i : Fin 17) : Enclosure :=
  match rows i with
  | .helper cs => helperBox cs
  | .angular p q negQ _ => angularBox p q negQ (centers i)

private theorem rowBox_correct (i : Fin 17) :
    (rowBox i).ContainsComplex (taylorCoefficient (rows i).continuation 1) := by
  fin_cases i
  · exact helper_correct _
  · exact helper_correct _
  · exact helper_correct _
  · exact helper_correct _
  · exact helper_correct _
  · exact helper_correct _
  · exact helper_correct _
  · exact helper_correct _
  · exact helper_correct _
  · exact helper_correct _
  · exact helper_correct _
  · exact helper_correct _
  · exact angular_correct _ _ _ _ _ box21
  · exact angular_correct _ _ _ _ _ box22
  · exact angular_correct _ _ _ _ _ box23
  · exact angular_correct _ _ _ _ _ box25
  · exact angular_correct _ _ _ _ _ box26


def mixtureBox : Enclosure := Enclosure.sum Finset.univ fun i : Fin 17 =>
  (Enclosure.exactValue (weight i)).times (rowBox i)

theorem mixtureBox_correct : mixtureBox.ContainsComplex (taylorCoefficient continuation 1) := by
  rw [mixture_taylor]
  exact Enclosure.complex_sum _ _ _ fun i _ => Enclosure.complex_scale _ (rowBox_correct i)

/-- Outward bounds for the actual leading Taylor coefficient of the entire
seventeen-row mixture, including both radial integrations in each angular row. -/
theorem mixture_leading :
    7119744349/10000000000 ≤ (taylorCoefficient continuation 1).re ∧
    (taylorCoefficient continuation 1).re ≤ 7119744354/10000000000 := by
  have hl : (7119744349/10000000000:ℚ)≤mixtureBox.center-mixtureBox.error := by decide +kernel
  have hu : mixtureBox.center+mixtureBox.error≤(7119744354/10000000000:ℚ) := by decide +kernel
  obtain ⟨x,hx,h⟩ := mixtureBox_correct
  rw [hx,Complex.ofReal_re]
  obtain ⟨hm,hp⟩ := abs_le.mp h
  have hl' := (Rat.cast_le (K:=ℝ)).2 hl
  have hu' := (Rat.cast_le (K:=ℝ)).2 hu
  push_cast at hl' hu'
  constructor <;> linarith

end Leading
end Grothendieck.Harmonic
