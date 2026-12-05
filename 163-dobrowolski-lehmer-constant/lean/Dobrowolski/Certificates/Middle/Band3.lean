import Dobrowolski.Certificates.Middle.Costs
import Dobrowolski.Certificates.MergedCell

namespace Dobrowolski.Certificates.Middle

open Polynomial Real OrbitDescent Spherical

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def packing24 : Parameters := ⟨18,23,(107823527/500000000),(427706483/1000000000),(3/21011)⟩
private theorem spectral24 : packing24.checks 21011 := by decide +kernel
private theorem field24 : ((56213973/20000000):ℚ) ≤ (packing24.floorLower 21011)+logLo (1725/1000) := by decide +kernel
private theorem degree24 : logHi ((2*21011-1:ℕ):ℚ) < ((21803/2048):ℚ) := by decide +kernel
private theorem valid24 : (stats21.mergedCell (21803/2048) (44217/4096) (56213973/20000000) extra21 3 3).valid := by decide +kernel

private theorem row24 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((21803/2048):ℝ) ((44217/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check21 (by decide : 3 ≤ 21011) (Parameters.uniform_floor spectral24)
    field24 gram_check256 penalty_check21 degree24 valid24 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing25 : Parameters := ⟨18,31,(107641873/500000000),(428469419/1000000000),(3/24392)⟩
private theorem spectral25 : packing25.checks 24392 := by decide +kernel
private theorem field25 : ((281230071/100000000):ℚ) ≤ (packing25.floorLower 24392)+logLo (1725/1000) := by decide +kernel
private theorem degree25 : logHi ((2*24392-1:ℕ):ℚ) < ((44217/4096):ℚ) := by decide +kernel
private theorem valid25 : (stats22.mergedCell (44217/4096) (11197/1024) (281230071/100000000) extra22 3 3).valid := by decide +kernel

private theorem row25 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((44217/4096):ℝ) ((11197/1024):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check22 (by decide : 3 ≤ 24392) (Parameters.uniform_floor spectral25)
    field25 gram_check256 penalty_check22 degree25 valid25 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing26 : Parameters := ⟨18,31,(215631487/1000000000),(107294429/250000000),(1/9347)⟩
private theorem spectral26 : packing26.checks 28041 := by decide +kernel
private theorem field26 : ((56275197/20000000):ℚ) ≤ (packing26.floorLower 28041)+logLo (1725/1000) := by decide +kernel
private theorem degree26 : logHi ((2*28041-1:ℕ):ℚ) < ((11197/1024):ℚ) := by decide +kernel
private theorem valid26 : (stats23.mergedCell (11197/1024) (45419/4096) (56275197/20000000) extra23 3 3).valid := by decide +kernel

private theorem row26 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((11197/1024):ℝ) ((45419/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check23 (by decide : 3 ≤ 28041) (Parameters.uniform_floor spectral26)
    field26 gram_check384 penalty_check23 degree26 valid26 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing27 : Parameters := ⟨18,31,(10798147/50000000),(85970571/200000000),(3/32711)⟩
private theorem spectral27 : packing27.checks 32711 := by decide +kernel
private theorem field27 : ((281515461/100000000):ℚ) ≤ (packing27.floorLower 32711)+logLo (1725/1000) := by decide +kernel
private theorem degree27 : logHi ((2*32711-1:ℕ):ℚ) < ((45419/4096):ℚ) := by decide +kernel
private theorem valid27 : (stats24.mergedCell (45419/4096) (45837/4096) (281515461/100000000) extra24 3 3).valid := by decide +kernel

private theorem row27 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((45419/4096):ℝ) ((45837/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check24 (by decide : 3 ≤ 32711) (Parameters.uniform_floor spectral27)
    field27 gram_check512 penalty_check24 degree27 valid27 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing28 : Parameters := ⟨18,31,(216155819/1000000000),(21512287/50000000),(1/12075)⟩
private theorem spectral28 : packing28.checks 36225 := by decide +kernel
private theorem field28 : ((281596817/100000000):ℚ) ≤ (packing28.floorLower 36225)+logLo (1725/1000) := by decide +kernel
private theorem degree28 : logHi ((2*36225-1:ℕ):ℚ) < ((45837/4096):ℚ) := by decide +kernel
private theorem valid28 : (stats25.mergedCell (45837/4096) (23201/2048) (281596817/100000000) extra25 3 3).valid := by decide +kernel

private theorem row28 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((45837/4096):ℝ) ((23201/2048):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check25 (by decide : 3 ≤ 36225) (Parameters.uniform_floor spectral28)
    field28 gram_check384 penalty_check25 degree28 valid28 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing29 : Parameters := ⟨18,31,(21638699/100000000),(53839579/125000000),(1/13861)⟩
private theorem spectral29 : packing29.checks 41583 := by decide +kernel
private theorem field29 : ((281694527/100000000):ℚ) ≤ (packing29.floorLower 41583)+logLo (1725/1000) := by decide +kernel
private theorem degree29 : logHi ((2*41583-1:ℕ):ℚ) < ((23201/2048):ℚ) := by decide +kernel
private theorem valid29 : (stats26.mergedCell (23201/2048) (11719/1024) (281694527/100000000) extra26 3 3).valid := by decide +kernel

private theorem row29 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((23201/2048):ℝ) ((11719/1024):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check26 (by decide : 3 ≤ 41583) (Parameters.uniform_floor spectral29)
    field29 gram_check384 penalty_check26 degree29 valid29 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing30 : Parameters := ⟨16,39,(113711379/500000000),(453429157/1000000000),(3/46685)⟩
private theorem spectral30 : packing30.checks 46685 := by decide +kernel
private theorem field30 : ((140883451/50000000):ℚ) ≤ (packing30.floorLower 46685)+logLo (1725/1000) := by decide +kernel
private theorem degree30 : logHi ((2*46685-1:ℕ):ℚ) < ((11719/1024):ℚ) := by decide +kernel
private theorem valid30 : (stats27.mergedCell (11719/1024) (47569/4096) (140883451/50000000) extra27 3 3).valid := by decide +kernel

private theorem row30 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((11719/1024):ℝ) ((47569/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check27 (by decide : 3 ≤ 46685) (Parameters.uniform_floor spectral30)
    field30 gram_check512 penalty_check27 degree30 valid30 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing31 : Parameters := ⟨18,39,(216473861/1000000000),(431606459/1000000000),(3/55291)⟩
private theorem spectral31 : packing31.checks 55291 := by decide +kernel
private theorem field31 : ((140938257/50000000):ℚ) ≤ (packing31.floorLower 55291)+logLo (1725/1000) := by decide +kernel
private theorem degree31 : logHi ((2*55291-1:ℕ):ℚ) < ((47569/4096):ℚ) := by decide +kernel
private theorem valid31 : (stats28.mergedCell (47569/4096) (24093/2048) (140938257/50000000) extra28 3 3).valid := by decide +kernel

private theorem row31 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((47569/4096):ℝ) ((24093/2048):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check28 (by decide : 3 ≤ 55291) (Parameters.uniform_floor spectral31)
    field31 gram_check384 penalty_check28 degree31 valid31 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

theorem band3 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((21803/2048):ℝ) ((24093/2048):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) := by
  let x := log (minpoly ℤ z).natDegree
  change ((21803/2048):ℝ) ≤ x ∧ x ≤ ((24093/2048):ℝ) at hx
  obtain ⟨hl,hu⟩ := hx
  by_cases h24 : x ≤ ((44217/4096):ℝ)
  · exact row24 hi hz hn hr hs ⟨hl,h24⟩
  by_cases h25 : x ≤ ((11197/1024):ℝ)
  · exact row25 hi hz hn hr hs ⟨(le_of_not_ge h24),h25⟩
  by_cases h26 : x ≤ ((45419/4096):ℝ)
  · exact row26 hi hz hn hr hs ⟨(le_of_not_ge h25),h26⟩
  by_cases h27 : x ≤ ((45837/4096):ℝ)
  · exact row27 hi hz hn hr hs ⟨(le_of_not_ge h26),h27⟩
  by_cases h28 : x ≤ ((23201/2048):ℝ)
  · exact row28 hi hz hn hr hs ⟨(le_of_not_ge h27),h28⟩
  by_cases h29 : x ≤ ((11719/1024):ℝ)
  · exact row29 hi hz hn hr hs ⟨(le_of_not_ge h28),h29⟩
  by_cases h30 : x ≤ ((47569/4096):ℝ)
  · exact row30 hi hz hn hr hs ⟨(le_of_not_ge h29),h30⟩
  exact row31 hi hz hn hr hs ⟨(le_of_not_ge h30),hu⟩

end Dobrowolski.Certificates.Middle
