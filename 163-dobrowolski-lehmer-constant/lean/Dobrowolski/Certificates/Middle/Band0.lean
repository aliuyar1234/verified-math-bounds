import Dobrowolski.Certificates.Middle.Costs
import Dobrowolski.Certificates.MergedCell

namespace Dobrowolski.Certificates.Middle

open Polynomial Real OrbitDescent Spherical

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem field0 : ((211341581/100000000):ℚ) ≤ (blichfeldtLower 35)+logLo (1725/1000) := by decide +kernel
private theorem degree0 : logHi ((2*35-1:ℕ):ℚ) < ((17/4):ℚ) := by decide +kernel
private theorem valid0 : (stats0.mergedCell (17/4) (8893/2048) (211341581/100000000) extra0 2 2).valid := by decide +kernel

private theorem row0 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((17/4):ℝ) ((8893/2048):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check0 (by decide : 3 ≤ 35) (uniform_blichfeldt_floor (k := 35) (by decide))
    field0 gram_check32 penalty_check0 degree0 valid0 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private theorem field1 : ((215261773/100000000):ℚ) ≤ (blichfeldtLower 38)+logLo (1725/1000) := by decide +kernel
private theorem degree1 : logHi ((2*38-1:ℕ):ℚ) < ((8893/2048):ℚ) := by decide +kernel
private theorem valid1 : (stats0.mergedCell (8893/2048) (9097/2048) (215261773/100000000) extra0 2 2).valid := by decide +kernel

private theorem row1 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((8893/2048):ℝ) ((9097/2048):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check0 (by decide : 3 ≤ 38) (uniform_blichfeldt_floor (k := 38) (by decide))
    field1 gram_check32 penalty_check0 degree1 valid1 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private theorem field2 : ((219682299/100000000):ℚ) ≤ (blichfeldtLower 42)+logLo (1725/1000) := by decide +kernel
private theorem degree2 : logHi ((2*42-1:ℕ):ℚ) < ((9097/2048):ℚ) := by decide +kernel
private theorem valid2 : (stats1.mergedCell (9097/2048) (9315/2048) (219682299/100000000) extra1 2 2).valid := by decide +kernel

private theorem row2 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((9097/2048):ℝ) ((9315/2048):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check1 (by decide : 3 ≤ 42) (uniform_blichfeldt_floor (k := 42) (by decide))
    field2 gram_check24 penalty_check1 degree2 valid2 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private theorem field3 : ((224226617/100000000):ℚ) ≤ (blichfeldtLower 47)+logLo (1725/1000) := by decide +kernel
private theorem degree3 : logHi ((2*47-1:ℕ):ℚ) < ((9315/2048):ℚ) := by decide +kernel
private theorem valid3 : (stats1.mergedCell (9315/2048) (19097/4096) (224226617/100000000) extra1 2 2).valid := by decide +kernel

private theorem row3 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((9315/2048):ℝ) ((19097/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check1 (by decide : 3 ≤ 47) (uniform_blichfeldt_floor (k := 47) (by decide))
    field3 gram_check24 penalty_check1 degree3 valid3 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private theorem field4 : ((113979941/50000000):ℚ) ≤ (blichfeldtLower 52)+logLo (1725/1000) := by decide +kernel
private theorem degree4 : logHi ((2*52-1:ℕ):ℚ) < ((19097/4096):ℚ) := by decide +kernel
private theorem valid4 : (stats1.mergedCell (19097/4096) (19547/4096) (113979941/50000000) extra1 2 2).valid := by decide +kernel

private theorem row4 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((19097/4096):ℝ) ((19547/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check1 (by decide : 3 ≤ 52) (uniform_blichfeldt_floor (k := 52) (by decide))
    field4 gram_check24 penalty_check1 degree4 valid4 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private theorem field5 : ((46439591/20000000):ℚ) ≤ (blichfeldtLower 59)+logLo (1725/1000) := by decide +kernel
private theorem degree5 : logHi ((2*59-1:ℕ):ℚ) < ((19547/4096):ℚ) := by decide +kernel
private theorem valid5 : (stats2.mergedCell (19547/4096) (10003/2048) (46439591/20000000) extra2 2 2).valid := by decide +kernel

private theorem row5 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((19547/4096):ℝ) ((10003/2048):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check2 (by decide : 3 ≤ 59) (uniform_blichfeldt_floor (k := 59) (by decide))
    field5 gram_check16 penalty_check2 degree5 valid5 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private theorem field6 : ((235599281/100000000):ℚ) ≤ (blichfeldtLower 66)+logLo (1725/1000) := by decide +kernel
private theorem degree6 : logHi ((2*66-1:ℕ):ℚ) < ((10003/2048):ℚ) := by decide +kernel
private theorem valid6 : (stats3.mergedCell (10003/2048) 5 (235599281/100000000) extra3 2 2).valid := by decide +kernel

private theorem row6 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((10003/2048):ℝ) (5:ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check3 (by decide : 3 ≤ 66) (uniform_blichfeldt_floor (k := 66) (by decide))
    field6 gram_check16 penalty_check3 degree6 valid6 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private theorem field7 : ((59688127/25000000):ℚ) ≤ (blichfeldtLower 74)+logLo (1725/1000) := by decide +kernel
private theorem degree7 : logHi ((2*74-1:ℕ):ℚ) < (5:ℚ) := by decide +kernel
private theorem valid7 : (stats4.mergedCell 5 (22835/4096) (59688127/25000000) extra4 2 2).valid := by decide +kernel

private theorem row7 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc (5:ℝ) ((22835/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check4 (by decide : 3 ≤ 74) (uniform_blichfeldt_floor (k := 74) (by decide))
    field7 gram_check24 penalty_check4 degree7 valid7 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

theorem band0 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((17/4):ℝ) ((22835/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) := by
  let x := log (minpoly ℤ z).natDegree
  change ((17/4):ℝ) ≤ x ∧ x ≤ ((22835/4096):ℝ) at hx
  obtain ⟨hl,hu⟩ := hx
  by_cases h0 : x ≤ ((8893/2048):ℝ)
  · exact row0 hi hz hn hr hs ⟨hl,h0⟩
  by_cases h1 : x ≤ ((9097/2048):ℝ)
  · exact row1 hi hz hn hr hs ⟨(le_of_not_ge h0),h1⟩
  by_cases h2 : x ≤ ((9315/2048):ℝ)
  · exact row2 hi hz hn hr hs ⟨(le_of_not_ge h1),h2⟩
  by_cases h3 : x ≤ ((19097/4096):ℝ)
  · exact row3 hi hz hn hr hs ⟨(le_of_not_ge h2),h3⟩
  by_cases h4 : x ≤ ((19547/4096):ℝ)
  · exact row4 hi hz hn hr hs ⟨(le_of_not_ge h3),h4⟩
  by_cases h5 : x ≤ ((10003/2048):ℝ)
  · exact row5 hi hz hn hr hs ⟨(le_of_not_ge h4),h5⟩
  by_cases h6 : x ≤ (5:ℝ)
  · exact row6 hi hz hn hr hs ⟨(le_of_not_ge h5),h6⟩
  exact row7 hi hz hn hr hs ⟨(le_of_not_ge h6),hu⟩

end Dobrowolski.Certificates.Middle
