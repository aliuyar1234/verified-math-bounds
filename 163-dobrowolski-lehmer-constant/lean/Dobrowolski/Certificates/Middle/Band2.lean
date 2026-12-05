import Dobrowolski.Certificates.Middle.Costs
import Dobrowolski.Certificates.MergedCell

namespace Dobrowolski.Certificates.Middle

open Polynomial Real OrbitDescent Spherical

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def packing16 : Parameters := ⟨22,11,(191984641/1000000000),(14871093/40000000),(3/3338)⟩
private theorem spectral16 : packing16.checks 3338 := by decide +kernel
private theorem field16 : ((27694197/10000000):ℚ) ≤ (packing16.floorLower 3338)+logLo (1725/1000) := by decide +kernel
private theorem degree16 : logHi ((2*3338-1:ℕ):ℚ) < ((36071/4096):ℚ) := by decide +kernel
private theorem valid16 : (stats13.mergedCell (36071/4096) (18567/2048) (27694197/10000000) extra13 3 3).valid := by decide +kernel

private theorem row16 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((36071/4096):ℝ) ((18567/2048):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check13 (by decide : 3 ≤ 3338) (Parameters.uniform_floor spectral16)
    field16 gram_check128 penalty_check13 degree16 valid16 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing17 : Parameters := ⟨20,15,(100244793/500000000),(78674483/200000000),(3/4327)⟩
private theorem spectral17 : packing17.checks 4327 := by decide +kernel
private theorem field17 : ((277878753/100000000):ℚ) ≤ (packing17.floorLower 4327)+logLo (1725/1000) := by decide +kernel
private theorem degree17 : logHi ((2*4327-1:ℕ):ℚ) < ((18567/2048):ℚ) := by decide +kernel
private theorem valid17 : (stats14.mergedCell (18567/2048) (9509/1024) (277878753/100000000) extra14 3 3).valid := by decide +kernel

private theorem row17 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((18567/2048):ℝ) ((9509/1024):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check14 (by decide : 3 ≤ 4327) (Parameters.uniform_floor spectral17)
    field17 gram_check192 penalty_check14 degree17 valid17 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing18 : Parameters := ⟨20,15,(101025693/500000000),(79315841/200000000),(3/5393)⟩
private theorem spectral18 : packing18.checks 5393 := by decide +kernel
private theorem field18 : ((139286977/50000000):ℚ) ≤ (packing18.floorLower 5393)+logLo (1725/1000) := by decide +kernel
private theorem degree18 : logHi ((2*5393-1:ℕ):ℚ) < ((9509/1024):ℚ) := by decide +kernel
private theorem valid18 : (stats15.mergedCell (9509/1024) (19549/2048) (139286977/50000000) extra15 3 3).valid := by decide +kernel

private theorem row18 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((9509/1024):ℝ) ((19549/2048):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check15 (by decide : 3 ≤ 5393) (Parameters.uniform_floor spectral18)
    field18 gram_check192 penalty_check15 degree18 valid18 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing19 : Parameters := ⟨20,15,(12718223/62500000),(399536999/1000000000),(1/2330)⟩
private theorem spectral19 : packing19.checks 6990 := by decide +kernel
private theorem field19 : ((8725673/3125000):ℚ) ≤ (packing19.floorLower 6990)+logLo (1725/1000) := by decide +kernel
private theorem degree19 : logHi ((2*6990-1:ℕ):ℚ) < ((19549/2048):ℚ) := by decide +kernel
private theorem valid19 : (stats16.mergedCell (19549/2048) (20069/2048) (8725673/3125000) extra16 3 3).valid := by decide +kernel

private theorem row19 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((19549/2048):ℝ) ((20069/2048):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check16 (by decide : 3 ≤ 6990) (Parameters.uniform_floor spectral19)
    field19 gram_check384 penalty_check16 degree19 valid19 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing20 : Parameters := ⟨18,19,(106745141/500000000),(210908751/500000000),(3/9010)⟩
private theorem spectral20 : packing20.checks 9010 := by decide +kernel
private theorem field20 : ((279799093/100000000):ℚ) ≤ (packing20.floorLower 9010)+logLo (1725/1000) := by decide +kernel
private theorem degree20 : logHi ((2*9010-1:ℕ):ℚ) < ((20069/2048):ℚ) := by decide +kernel
private theorem valid20 : (stats17.mergedCell (20069/2048) (40953/4096) (279799093/100000000) extra17 3 3).valid := by decide +kernel

private theorem row20 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((20069/2048):ℝ) ((40953/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check17 (by decide : 3 ≤ 9010) (Parameters.uniform_floor spectral20)
    field20 gram_check192 penalty_check17 degree20 valid20 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing21 : Parameters := ⟨20,19,(102223839/500000000),(80799393/200000000),(3/10994)⟩
private theorem spectral21 : packing21.checks 10994 := by decide +kernel
private theorem field21 : ((70041141/25000000):ℚ) ≤ (packing21.floorLower 10994)+logLo (1725/1000) := by decide +kernel
private theorem degree21 : logHi ((2*10994-1:ℕ):ℚ) < ((40953/4096):ℚ) := by decide +kernel
private theorem valid21 : (stats18.mergedCell (40953/4096) (21007/2048) (70041141/25000000) extra18 3 3).valid := by decide +kernel

private theorem row21 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((40953/4096):ℝ) ((21007/2048):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check18 (by decide : 3 ≤ 10994) (Parameters.uniform_floor spectral21)
    field21 gram_check384 penalty_check18 degree21 valid21 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing22 : Parameters := ⟨18,23,(13409317/62500000),(425460241/1000000000),(3/14245)⟩
private theorem spectral22 : packing22.checks 14245 := by decide +kernel
private theorem field22 : ((140294091/50000000):ℚ) ≤ (packing22.floorLower 14245)+logLo (1725/1000) := by decide +kernel
private theorem degree22 : logHi ((2*14245-1:ℕ):ℚ) < ((21007/2048):ℚ) := by decide +kernel
private theorem valid22 : (stats19.mergedCell (21007/2048) (42817/4096) (140294091/50000000) extra19 3 3).valid := by decide +kernel

private theorem row22 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((21007/2048):ℝ) ((42817/4096):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check19 (by decide : 3 ≤ 14245) (Parameters.uniform_floor spectral22)
    field22 gram_check256 penalty_check19 degree22 valid22 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

private def packing23 : Parameters := ⟨18,23,(215156569/1000000000),(21335151/50000000),(3/17330)⟩
private theorem spectral23 : packing23.checks 17330 := by decide +kernel
private theorem field23 : ((2246833/800000):ℚ) ≤ (packing23.floorLower 17330)+logLo (1725/1000) := by decide +kernel
private theorem degree23 : logHi ((2*17330-1:ℕ):ℚ) < ((42817/4096):ℚ) := by decide +kernel
private theorem valid23 : (stats20.mergedCell (42817/4096) (21803/2048) (2246833/800000) extra20 3 3).valid := by decide +kernel

private theorem row23 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((42817/4096):ℝ) ((21803/2048):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) :=
  merged_cell_sound profile_check20 (by decide : 3 ≤ 17330) (Parameters.uniform_floor spectral23)
    field23 gram_check256 penalty_check20 degree23 valid23 hi hz hn hr hs (by norm_num at hx ⊢; exact hx)

theorem band2 {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc ((36071/4096):ℝ) ((21803/2048):ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) := by
  let x := log (minpoly ℤ z).natDegree
  change ((36071/4096):ℝ) ≤ x ∧ x ≤ ((21803/2048):ℝ) at hx
  obtain ⟨hl,hu⟩ := hx
  by_cases h16 : x ≤ ((18567/2048):ℝ)
  · exact row16 hi hz hn hr hs ⟨hl,h16⟩
  by_cases h17 : x ≤ ((9509/1024):ℝ)
  · exact row17 hi hz hn hr hs ⟨(le_of_not_ge h16),h17⟩
  by_cases h18 : x ≤ ((19549/2048):ℝ)
  · exact row18 hi hz hn hr hs ⟨(le_of_not_ge h17),h18⟩
  by_cases h19 : x ≤ ((20069/2048):ℝ)
  · exact row19 hi hz hn hr hs ⟨(le_of_not_ge h18),h19⟩
  by_cases h20 : x ≤ ((40953/4096):ℝ)
  · exact row20 hi hz hn hr hs ⟨(le_of_not_ge h19),h20⟩
  by_cases h21 : x ≤ ((21007/2048):ℝ)
  · exact row21 hi hz hn hr hs ⟨(le_of_not_ge h20),h21⟩
  by_cases h22 : x ≤ ((42817/4096):ℝ)
  · exact row22 hi hz hn hr hs ⟨(le_of_not_ge h21),h22⟩
  exact row23 hi hz hn hr hs ⟨(le_of_not_ge h22),hu⟩

end Dobrowolski.Certificates.Middle
