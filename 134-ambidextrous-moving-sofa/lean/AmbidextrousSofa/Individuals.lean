import AmbidextrousSofa.Individuals.Case02
import AmbidextrousSofa.Individuals.Case03
import AmbidextrousSofa.Individuals.Case04
import AmbidextrousSofa.Individuals.Case05
import AmbidextrousSofa.Individuals.Case06
import AmbidextrousSofa.Individuals.Case07
import AmbidextrousSofa.Individuals.Case12
import AmbidextrousSofa.Individuals.Case13
import AmbidextrousSofa.Individuals.Case14
import AmbidextrousSofa.Individuals.Case15
import AmbidextrousSofa.Individuals.Case16
import AmbidextrousSofa.Individuals.Case17
import AmbidextrousSofa.Individuals.Case20
import AmbidextrousSofa.Individuals.Case21
import AmbidextrousSofa.Individuals.Case22
import AmbidextrousSofa.Individuals.Case23
import AmbidextrousSofa.Individuals.Case24
import AmbidextrousSofa.Individuals.Case25
import AmbidextrousSofa.Individuals.Case26
import AmbidextrousSofa.Individuals.Case27
import AmbidextrousSofa.Individuals.Case30
import AmbidextrousSofa.Individuals.Case31
import AmbidextrousSofa.Individuals.Case32
import AmbidextrousSofa.Individuals.Case33
import AmbidextrousSofa.Individuals.Case34
import AmbidextrousSofa.Individuals.Case35
import AmbidextrousSofa.Individuals.Case36
import AmbidextrousSofa.Individuals.Case37
import AmbidextrousSofa.Individuals.Case40
import AmbidextrousSofa.Individuals.Case41
import AmbidextrousSofa.Individuals.Case42
import AmbidextrousSofa.Individuals.Case43
import AmbidextrousSofa.Individuals.Case44
import AmbidextrousSofa.Individuals.Case45
import AmbidextrousSofa.Individuals.Case46
import AmbidextrousSofa.Individuals.Case47
import AmbidextrousSofa.Individuals.Case50
import AmbidextrousSofa.Individuals.Case51
import AmbidextrousSofa.Individuals.Case52
import AmbidextrousSofa.Individuals.Case53
import AmbidextrousSofa.Individuals.Case54
import AmbidextrousSofa.Individuals.Case55
import AmbidextrousSofa.Individuals.Case56
import AmbidextrousSofa.Individuals.Case57
import AmbidextrousSofa.Individuals.Case60
import AmbidextrousSofa.Individuals.Case61
import AmbidextrousSofa.Individuals.Case62
import AmbidextrousSofa.Individuals.Case63
import AmbidextrousSofa.Individuals.Case64
import AmbidextrousSofa.Individuals.Case65
import AmbidextrousSofa.Individuals.Case66
import AmbidextrousSofa.Individuals.Case67
import AmbidextrousSofa.Individuals.Case70
import AmbidextrousSofa.Individuals.Case71
import AmbidextrousSofa.Individuals.Case72
import AmbidextrousSofa.Individuals.Case73
import AmbidextrousSofa.Individuals.Case74
import AmbidextrousSofa.Individuals.Case75
import AmbidextrousSofa.Individuals.Case76
import AmbidextrousSofa.Individuals.Case77

namespace AmbidextrousSofa
open Set MeasureTheory

/-- Only the four core orientation pairs can contain a body at the screening threshold. -/
theorem individual_orientation_cases {S s m e z} (b : CaseBody S s m e z) (compact : IsCompact S)
    (large : ENNReal.ofReal screeningThreshold ≤ volume S) : m.val≤1 ∧ e.val≤1 := by
  fin_cases m <;> fin_cases e
  · decide
  · decide
  · exact (Radix.Case02.impossible b compact large).elim
  · exact (Radix.Case03.impossible b compact large).elim
  · exact (Radix.Case04.impossible b compact large).elim
  · exact (Radix.Case05.impossible b compact large).elim
  · exact (Radix.Case06.impossible b compact large).elim
  · exact (Radix.Case07.impossible b compact large).elim
  · decide
  · decide
  · exact (Radix.Case12.impossible b compact large).elim
  · exact (Radix.Case13.impossible b compact large).elim
  · exact (Radix.Case14.impossible b compact large).elim
  · exact (Radix.Case15.impossible b compact large).elim
  · exact (Radix.Case16.impossible b compact large).elim
  · exact (Radix.Case17.impossible b compact large).elim
  · exact (Radix.Case20.impossible b compact large).elim
  · exact (Radix.Case21.impossible b compact large).elim
  · exact (Radix.Case22.impossible b compact large).elim
  · exact (Radix.Case23.impossible b compact large).elim
  · exact (Radix.Case24.impossible b compact large).elim
  · exact (Radix.Case25.impossible b compact large).elim
  · exact (Radix.Case26.impossible b compact large).elim
  · exact (Radix.Case27.impossible b compact large).elim
  · exact (Radix.Case30.impossible b compact large).elim
  · exact (Radix.Case31.impossible b compact large).elim
  · exact (Radix.Case32.impossible b compact large).elim
  · exact (Radix.Case33.impossible b compact large).elim
  · exact (Radix.Case34.impossible b compact large).elim
  · exact (Radix.Case35.impossible b compact large).elim
  · exact (Radix.Case36.impossible b compact large).elim
  · exact (Radix.Case37.impossible b compact large).elim
  · exact (Radix.Case40.impossible b compact large).elim
  · exact (Radix.Case41.impossible b compact large).elim
  · exact (Radix.Case42.impossible b compact large).elim
  · exact (Radix.Case43.impossible b compact large).elim
  · exact (Radix.Case44.impossible b compact large).elim
  · exact (Radix.Case45.impossible b compact large).elim
  · exact (Radix.Case46.impossible b compact large).elim
  · exact (Radix.Case47.impossible b compact large).elim
  · exact (Radix.Case50.impossible b compact large).elim
  · exact (Radix.Case51.impossible b compact large).elim
  · exact (Radix.Case52.impossible b compact large).elim
  · exact (Radix.Case53.impossible b compact large).elim
  · exact (Radix.Case54.impossible b compact large).elim
  · exact (Radix.Case55.impossible b compact large).elim
  · exact (Radix.Case56.impossible b compact large).elim
  · exact (Radix.Case57.impossible b compact large).elim
  · exact (Radix.Case60.impossible b compact large).elim
  · exact (Radix.Case61.impossible b compact large).elim
  · exact (Radix.Case62.impossible b compact large).elim
  · exact (Radix.Case63.impossible b compact large).elim
  · exact (Radix.Case64.impossible b compact large).elim
  · exact (Radix.Case65.impossible b compact large).elim
  · exact (Radix.Case66.impossible b compact large).elim
  · exact (Radix.Case67.impossible b compact large).elim
  · exact (Radix.Case70.impossible b compact large).elim
  · exact (Radix.Case71.impossible b compact large).elim
  · exact (Radix.Case72.impossible b compact large).elim
  · exact (Radix.Case73.impossible b compact large).elim
  · exact (Radix.Case74.impossible b compact large).elim
  · exact (Radix.Case75.impossible b compact large).elim
  · exact (Radix.Case76.impossible b compact large).elim
  · exact (Radix.Case77.impossible b compact large).elim

end AmbidextrousSofa
