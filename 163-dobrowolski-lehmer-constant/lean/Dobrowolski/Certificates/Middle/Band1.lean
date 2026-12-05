import Dobrowolski.Certificates.Middle.Costs
import Dobrowolski.Certificates.MergedCell

namespace Dobrowolski.Certificates.Middle

open Polynomial Real OrbitDescent Spherical

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem field8 : ((6265431/2500000):ℚ) ≤ (blichfeldtLower 131)+logLo (1725/1000) := by decide +kernel
private theorem degree8 : logHi ((2*131-1:ℕ):ℚ) < ((22835/4096):ℚ) := by decide +kernel
private theorem valid8 : (stats5.mergedCell (22835/4096) (25691/4096) (6265431/2500000) extra5 2 2).valid := by decide +kernel

private theorem row8 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((22835/4096):ℝ) ((25691/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check5 (by decide : 3 ≤ 131) (uniform_blichfeldt_floor (k := 131) (by decide))
    field8 gram_check32 penalty_check5 degree8 valid8 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private theorem field9 : ((259084091/100000000):ℚ) ≤ (blichfeldtLower 264)+logLo (1725/1000) := by decide +kernel
private theorem degree9 : logHi ((2*264-1:ℕ):ℚ) < ((25691/4096):ℚ) := by decide +kernel
private theorem valid9 : (stats6.mergedCell (25691/4096) (28175/4096) (259084091/100000000) extra6 2 2).valid := by decide +kernel

private theorem row9 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((25691/4096):ℝ) ((28175/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check6 (by decide : 3 ≤ 264) (uniform_blichfeldt_floor (k := 264) (by decide))
    field9 gram_check48 penalty_check6 degree9 valid9 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private theorem field10 : ((10529013/4000000):ℚ) ≤ (blichfeldtLower 485)+logLo (1725/1000) := by decide +kernel
private theorem degree10 : logHi ((2*485-1:ℕ):ℚ) < ((28175/4096):ℚ) := by decide +kernel
private theorem valid10 : (stats7.mergedCell (28175/4096) (1841/256) (10529013/4000000) extra7 2 2).valid := by decide +kernel

private theorem row10 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((28175/4096):ℝ) ((1841/256):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check7 (by decide : 3 ≤ 485) (uniform_blichfeldt_floor (k := 485) (by decide))
    field10 gram_check32 penalty_check7 degree10 valid10 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing11 : Parameters := ⟨30,5,(151871757/1000000000),(134422137/500000000),(1/221)⟩
private theorem spectral11 : packing11.checks 663 := by decide +kernel
private theorem field11 : ((16609157/6250000):ℚ) ≤ (packing11.floorLower 663)+logLo (1725/1000) := by decide +kernel
private theorem degree11 : logHi ((2*663-1:ℕ):ℚ) < ((1841/256):ℚ) := by decide +kernel
private theorem valid11 : (stats8.mergedCell (1841/256) (30723/4096) (16609157/6250000) extra8 2 2).valid := by decide +kernel

private theorem row11 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((1841/256):ℝ) ((30723/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check8 (by decide : 3 ≤ 663) (Parameters.uniform_floor spectral11)
    field11 gram_check96 penalty_check8 degree11 valid11 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing12 : Parameters := ⟨24,7,(172360607/1000000000),(160191521/500000000),(3/904)⟩
private theorem spectral12 : packing12.checks 904 := by decide +kernel
private theorem field12 : ((134410089/50000000):ℚ) ≤ (packing12.floorLower 904)+logLo (1725/1000) := by decide +kernel
private theorem degree12 : logHi ((2*904-1:ℕ):ℚ) < ((30723/4096):ℚ) := by decide +kernel
private theorem valid12 : (stats9.mergedCell (30723/4096) (31969/4096) (134410089/50000000) extra9 2 2).valid := by decide +kernel

private theorem row12 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((30723/4096):ℝ) ((31969/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check9 (by decide : 3 ≤ 904) (Parameters.uniform_floor spectral12)
    field12 gram_check64 penalty_check9 degree12 valid12 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing13 : Parameters := ⟨26,7,(21299709/125000000),(317568157/1000000000),(3/1226)⟩
private theorem spectral13 : packing13.checks 1226 := by decide +kernel
private theorem field13 : ((16963109/6250000):ℚ) ≤ (packing13.floorLower 1226)+logLo (1725/1000) := by decide +kernel
private theorem degree13 : logHi ((2*1226-1:ℕ):ℚ) < ((31969/4096):ℚ) := by decide +kernel
private theorem valid13 : (stats10.mergedCell (31969/4096) (8367/1024) (16963109/6250000) extra10 2 3).valid := by decide +kernel

private theorem row13 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((31969/4096):ℝ) ((8367/1024):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check10 (by decide : 3 ≤ 1226) (Parameters.uniform_floor spectral13)
    field13 gram_check64 penalty_check10 degree13 valid13 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing14 : Parameters := ⟨24,9,(89729517/500000000),(342511477/1000000000),(3/1768)⟩
private theorem spectral14 : packing14.checks 1768 := by decide +kernel
private theorem field14 : ((273878317/100000000):ℚ) ≤ (packing14.floorLower 1768)+logLo (1725/1000) := by decide +kernel
private theorem degree14 : logHi ((2*1768-1:ℕ):ℚ) < ((8367/1024):ℚ) := by decide +kernel
private theorem valid14 : (stats11.mergedCell (8367/1024) (8735/1024) (273878317/100000000) extra11 3 3).valid := by decide +kernel

private theorem row14 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((8367/1024):ℝ) ((8735/1024):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check11 (by decide : 3 ≤ 1768) (Parameters.uniform_floor spectral14)
    field14 gram_check128 penalty_check11 degree14 valid14 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing15 : Parameters := ⟨22,11,(189436987/1000000000),(183272893/500000000),(1/844)⟩
private theorem spectral15 : packing15.checks 2532 := by decide +kernel
private theorem field15 : ((275780977/100000000):ℚ) ≤ (packing15.floorLower 2532)+logLo (1725/1000) := by decide +kernel
private theorem degree15 : logHi ((2*2532-1:ℕ):ℚ) < ((8735/1024):ℚ) := by decide +kernel
private theorem valid15 : (stats12.mergedCell (8735/1024) (36071/4096) (275780977/100000000) extra12 3 3).valid := by decide +kernel

private theorem row15 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((8735/1024):ℝ) ((36071/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check12 (by decide : 3 ≤ 2532) (Parameters.uniform_floor spectral15)
    field15 gram_check96 penalty_check12 degree15 valid15 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

theorem band1 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((22835/4096):ℝ) ((36071/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) := by
  let x := log (minpoly ℤ z).natDegree
  change ((22835/4096):ℝ) ≤ x ∧ x ≤ ((36071/4096):ℝ) at hx
  obtain ⟨hl,hu⟩ := hx
  by_cases h8 : x ≤ ((25691/4096):ℝ)
  · exact row8 hi hz hn hr hs ⟨hl,h8⟩
  by_cases h9 : x ≤ ((28175/4096):ℝ)
  · exact row9 hi hz hn hr hs ⟨(le_of_not_ge h8),h9⟩
  by_cases h10 : x ≤ ((1841/256):ℝ)
  · exact row10 hi hz hn hr hs ⟨(le_of_not_ge h9),h10⟩
  by_cases h11 : x ≤ ((30723/4096):ℝ)
  · exact row11 hi hz hn hr hs ⟨(le_of_not_ge h10),h11⟩
  by_cases h12 : x ≤ ((31969/4096):ℝ)
  · exact row12 hi hz hn hr hs ⟨(le_of_not_ge h11),h12⟩
  by_cases h13 : x ≤ ((8367/1024):ℝ)
  · exact row13 hi hz hn hr hs ⟨(le_of_not_ge h12),h13⟩
  by_cases h14 : x ≤ ((8735/1024):ℝ)
  · exact row14 hi hz hn hr hs ⟨(le_of_not_ge h13),h14⟩
  exact row15 hi hz hn hr hs ⟨(le_of_not_ge h14),hu⟩

end Dobrowolski.Certificates.Middle
