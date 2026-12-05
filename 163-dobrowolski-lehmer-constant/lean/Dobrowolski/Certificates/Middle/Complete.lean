import Dobrowolski.Certificates.Middle.Band0
import Dobrowolski.Certificates.Middle.Band1
import Dobrowolski.Certificates.Middle.Band2
import Dobrowolski.Certificates.Middle.Band3
import Dobrowolski.Certificates.Middle.Band4
import Dobrowolski.Certificates.Middle.Band5

namespace Dobrowolski.Certificates.Middle

open Real Polynomial OrbitDescent

theorem middle_bounds {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((17/4):ℝ) (27:ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) := by
  let x := log (minpoly ℤ z).natDegree
  change ((17/4):ℝ) ≤ x ∧ x ≤ (27:ℝ) at hx
  obtain ⟨hl,hu⟩ := hx
  by_cases h0 : x ≤ ((22835/4096):ℝ)
  · exact band0 hi hz hn hr hs ⟨hl,h0⟩
  by_cases h1 : x ≤ ((36071/4096):ℝ)
  · exact band1 hi hz hn hr hs ⟨(le_of_not_ge h0),h1⟩
  by_cases h2 : x ≤ ((21803/2048):ℝ)
  · exact band2 hi hz hn hr hs ⟨(le_of_not_ge h1),h2⟩
  by_cases h3 : x ≤ ((24093/2048):ℝ)
  · exact band3 hi hz hn hr hs ⟨(le_of_not_ge h2),h3⟩
  by_cases h4 : x ≤ ((4471/256):ℝ)
  · exact band4 hi hz hn hr hs ⟨(le_of_not_ge h3),h4⟩
  exact band5 hi hz hn hr hs ⟨(le_of_not_ge h4),hu⟩

end Dobrowolski.Certificates.Middle
