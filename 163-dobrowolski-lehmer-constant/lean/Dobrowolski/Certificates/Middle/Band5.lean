import Dobrowolski.Certificates.Middle.Costs
import Dobrowolski.Certificates.MergedCell

namespace Dobrowolski.Certificates.Middle

open Polynomial Real OrbitDescent Spherical

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def packing40 : Parameters := ⟨16,255,(114505939/500000000),(228994391/500000000),(3/10000000)⟩
private theorem spectral40 : packing40.checks 10000000 := by decide +kernel
private theorem field40 : ((141350869/50000000):ℚ) ≤ (packing40.floorLower 10000000)+logLo (1725/1000) := by decide +kernel
private theorem degree40 : logHi ((2*10000000-1:ℕ):ℚ) < ((4471/256):ℚ) := by decide +kernel
private theorem valid40 : (stats37.mergedCell (4471/256) (82483/4096) (141350869/50000000) extra37 4 4).valid := by decide +kernel

private theorem row40 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((4471/256):ℝ) ((82483/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check37 (by decide : 3 ≤ 10000000) (Parameters.uniform_floor spectral40)
    field40 gram_check48 penalty_check37 degree40 valid40 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing41 : Parameters := ⟨16,255,(114505939/500000000),(228994391/500000000),(3/10000000)⟩
private theorem spectral41 : packing41.checks 10000000 := by decide +kernel
private theorem field41 : ((141350869/50000000):ℚ) ≤ (packing41.floorLower 10000000)+logLo (1725/1000) := by decide +kernel
private theorem degree41 : logHi ((2*10000000-1:ℕ):ℚ) < ((82483/4096):ℚ) := by decide +kernel
private theorem valid41 : (stats38.mergedCell (82483/4096) (49191/2048) (141350869/50000000) extra38 4 4).valid := by decide +kernel

private theorem row41 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((82483/4096):ℝ) ((49191/2048):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check38 (by decide : 3 ≤ 10000000) (Parameters.uniform_floor spectral41)
    field41 gram_check64 penalty_check38 degree41 valid41 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing42 : Parameters := ⟨16,255,(114505939/500000000),(228994391/500000000),(3/10000000)⟩
private theorem spectral42 : packing42.checks 10000000 := by decide +kernel
private theorem field42 : ((141350869/50000000):ℚ) ≤ (packing42.floorLower 10000000)+logLo (1725/1000) := by decide +kernel
private theorem degree42 : logHi ((2*10000000-1:ℕ):ℚ) < ((49191/2048):ℚ) := by decide +kernel
private theorem valid42 : (stats39.mergedCell (49191/2048) 27 (141350869/50000000) extra39 4 4).valid := by decide +kernel

private theorem row42 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((49191/2048):ℝ) (27:ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check39 (by decide : 3 ≤ 10000000) (Parameters.uniform_floor spectral42)
    field42 gram_check24 penalty_check39 degree42 valid42 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

theorem band5 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((4471/256):ℝ) (27:ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) := by
  let x := log (minpoly ℤ z).natDegree
  change ((4471/256):ℝ) ≤ x ∧ x ≤ (27:ℝ) at hx
  obtain ⟨hl,hu⟩ := hx
  by_cases h40 : x ≤ ((82483/4096):ℝ)
  · exact row40 hi hz hn hr hs ⟨hl,h40⟩
  by_cases h41 : x ≤ ((49191/2048):ℝ)
  · exact row41 hi hz hn hr hs ⟨(le_of_not_ge h40),h41⟩
  exact row42 hi hz hn hr hs ⟨(le_of_not_ge h41),hu⟩

end Dobrowolski.Certificates.Middle
