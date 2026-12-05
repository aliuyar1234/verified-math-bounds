import Dobrowolski.Certificates.Middle.Costs
import Dobrowolski.Certificates.MergedCell

namespace Dobrowolski.Certificates.Middle

open Polynomial Real OrbitDescent Spherical

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def packing32 : Parameters := ⟨18,39,(13542503/62500000),(86405039/200000000),(3/64280)⟩
private theorem spectral32 : packing32.checks 64280 := by decide +kernel
private theorem field32 : ((140980611/50000000):ℚ) ≤ (packing32.floorLower 64280)+logLo (1725/1000) := by decide +kernel
private theorem degree32 : logHi ((2*64280-1:ℕ):ℚ) < ((24093/2048):ℚ) := by decide +kernel
private theorem valid32 : (stats29.mergedCell (24093/2048) (49247/4096) (140980611/50000000) extra29 3 3).valid := by decide +kernel

private theorem row32 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((24093/2048):ℝ) ((49247/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check29 (by decide : 3 ≤ 64280) (Parameters.uniform_floor spectral32)
    field32 gram_check512 penalty_check29 degree32 valid32 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing33 : Parameters := ⟨16,47,(56989243/250000000),(113732223/250000000),(1/27762)⟩
private theorem spectral33 : packing33.checks 83286 := by decide +kernel
private theorem field33 : ((282082533/100000000):ℚ) ≤ (packing33.floorLower 83286)+logLo (1725/1000) := by decide +kernel
private theorem degree33 : logHi ((2*83286-1:ℕ):ℚ) < ((49247/4096):ℚ) := by decide +kernel
private theorem valid33 : (stats30.mergedCell (49247/4096) (6313/512) (282082533/100000000) extra30 3 3).valid := by decide +kernel

private theorem row33 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((49247/4096):ℝ) ((6313/512):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check30 (by decide : 3 ≤ 83286) (Parameters.uniform_floor spectral33)
    field33 gram_check384 penalty_check30 degree33 valid33 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing34 : Parameters := ⟨16,47,(114124621/500000000),(91104347/200000000),(1/37734)⟩
private theorem spectral34 : packing34.checks 113202 := by decide +kernel
private theorem field34 : ((282205571/100000000):ℚ) ≤ (packing34.floorLower 113202)+logLo (1725/1000) := by decide +kernel
private theorem degree34 : logHi ((2*113202-1:ℕ):ℚ) < ((6313/512):ℚ) := by decide +kernel
private theorem valid34 : (stats31.mergedCell (6313/512) (51847/4096) (282205571/100000000) extra31 3 3).valid := by decide +kernel

private theorem row34 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((6313/512):ℝ) ((51847/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check31 (by decide : 3 ≤ 113202) (Parameters.uniform_floor spectral34)
    field34 gram_check192 penalty_check31 degree34 valid34 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing35 : Parameters := ⟨16,63,(228278473/1000000000),(18239907/40000000),(3/157127)⟩
private theorem spectral35 : packing35.checks 157127 := by decide +kernel
private theorem field35 : ((282304319/100000000):ℚ) ≤ (packing35.floorLower 157127)+logLo (1725/1000) := by decide +kernel
private theorem degree35 : logHi ((2*157127-1:ℕ):ℚ) < ((51847/4096):ℚ) := by decide +kernel
private theorem valid35 : (stats32.mergedCell (51847/4096) (27235/2048) (282304319/100000000) extra32 3 3).valid := by decide +kernel

private theorem row35 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((51847/4096):ℝ) ((27235/2048):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check32 (by decide : 3 ≤ 157127) (Parameters.uniform_floor spectral35)
    field35 gram_check192 penalty_check32 degree35 valid35 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing36 : Parameters := ⟨16,63,(228648993/1000000000),(114186717/250000000),(3/298102)⟩
private theorem spectral36 : packing36.checks 298102 := by decide +kernel
private theorem field36 : ((70614079/25000000):ℚ) ≤ (packing36.floorLower 298102)+logLo (1725/1000) := by decide +kernel
private theorem degree36 : logHi ((2*298102-1:ℕ):ℚ) < ((27235/2048):ℚ) := by decide +kernel
private theorem valid36 : (stats33.mergedCell (27235/2048) (28563/2048) (70614079/25000000) extra33 3 3).valid := by decide +kernel

private theorem row36 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((27235/2048):ℝ) ((28563/2048):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check33 (by decide : 3 ≤ 298102) (Parameters.uniform_floor spectral36)
    field36 gram_check96 penalty_check33 degree36 valid36 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing37 : Parameters := ⟨16,79,(114395677/500000000),(28576799/62500000),(1/190045)⟩
private theorem spectral37 : packing37.checks 570135 := by decide +kernel
private theorem field37 : ((70638229/25000000):ℚ) ≤ (packing37.floorLower 570135)+logLo (1725/1000) := by decide +kernel
private theorem degree37 : logHi ((2*570135-1:ℕ):ℚ) < ((28563/2048):ℚ) := by decide +kernel
private theorem valid37 : (stats34.mergedCell (28563/2048) (61143/4096) (70638229/25000000) extra34 3 3).valid := by decide +kernel

private theorem row37 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((28563/2048):ℝ) ((61143/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check34 (by decide : 3 ≤ 570135) (Parameters.uniform_floor spectral37)
    field37 gram_check64 penalty_check34 degree37 valid37 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing38 : Parameters := ⟨16,127,(228898871/1000000000),(28603639/62500000),(3/1520185)⟩
private theorem spectral38 : packing38.checks 1520185 := by decide +kernel
private theorem field38 : ((141318849/50000000):ℚ) ≤ (packing38.floorLower 1520185)+logLo (1725/1000) := by decide +kernel
private theorem degree38 : logHi ((2*1520185-1:ℕ):ℚ) < ((61143/4096):ℚ) := by decide +kernel
private theorem valid38 : (stats35.mergedCell (61143/4096) (66089/4096) (141318849/50000000) extra35 3 4).valid := by decide +kernel

private theorem row38 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((61143/4096):ℝ) ((66089/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check35 (by decide : 3 ≤ 1520185) (Parameters.uniform_floor spectral38)
    field38 gram_check192 penalty_check35 degree38 valid38 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing39 : Parameters := ⟨16,159,(229000627/1000000000),(178872/390625),(3/5085289)⟩
private theorem spectral39 : packing39.checks 5085289 := by decide +kernel
private theorem field39 : ((70671769/25000000):ℚ) ≤ (packing39.floorLower 5085289)+logLo (1725/1000) := by decide +kernel
private theorem degree39 : logHi ((2*5085289-1:ℕ):ℚ) < ((66089/4096):ℚ) := by decide +kernel
private theorem valid39 : (stats36.mergedCell (66089/4096) (4471/256) (70671769/25000000) extra36 4 4).valid := by decide +kernel

private theorem row39 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((66089/4096):ℝ) ((4471/256):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check36 (by decide : 3 ≤ 5085289) (Parameters.uniform_floor spectral39)
    field39 gram_check128 penalty_check36 degree39 valid39 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

theorem band4 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((24093/2048):ℝ) ((4471/256):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) := by
  let x := log (minpoly ℤ z).natDegree
  change ((24093/2048):ℝ) ≤ x ∧ x ≤ ((4471/256):ℝ) at hx
  obtain ⟨hl,hu⟩ := hx
  by_cases h32 : x ≤ ((49247/4096):ℝ)
  · exact row32 hi hz hn hr hs ⟨hl,h32⟩
  by_cases h33 : x ≤ ((6313/512):ℝ)
  · exact row33 hi hz hn hr hs ⟨(le_of_not_ge h32),h33⟩
  by_cases h34 : x ≤ ((51847/4096):ℝ)
  · exact row34 hi hz hn hr hs ⟨(le_of_not_ge h33),h34⟩
  by_cases h35 : x ≤ ((27235/2048):ℝ)
  · exact row35 hi hz hn hr hs ⟨(le_of_not_ge h34),h35⟩
  by_cases h36 : x ≤ ((28563/2048):ℝ)
  · exact row36 hi hz hn hr hs ⟨(le_of_not_ge h35),h36⟩
  by_cases h37 : x ≤ ((61143/4096):ℝ)
  · exact row37 hi hz hn hr hs ⟨(le_of_not_ge h36),h37⟩
  by_cases h38 : x ≤ ((66089/4096):ℝ)
  · exact row38 hi hz hn hr hs ⟨(le_of_not_ge h37),h38⟩
  exact row39 hi hz hn hr hs ⟨(le_of_not_ge h38),hu⟩

end Dobrowolski.Certificates.Middle
