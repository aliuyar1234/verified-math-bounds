import Polya.R1Coefficient
import Polya.Covers.D2
import Polya.Covers.D3
import Polya.Covers.D4
import Polya.Covers.D5
import Polya.Covers.D6
import Polya.Covers.D7
import Polya.Covers.D8
import Polya.Covers.D9
import Polya.Covers.D10

namespace Polya.R1

theorem dimension2 (s : ScalarState 2) (hm : 0 < s.mass) :
    (713446 / 10^6 : ℝ) ≤ s.mass ^ (-(2:ℝ)/2) := by
  have h := coefficient_of_cover (c := mkRat 713446 (10^6)) D2.cutoff D2.covered (by decide +kernel) (by convert D2.rounded_power using 1 <;> decide +kernel) s hm
  calc
    _ = ((mkRat 713446 (10^6) : ℚ):ℝ) := by norm_num [Rat.mkRat_eq_div]
    _ ≤ _ := h

theorem dimension3 (s : ScalarState 3) (hm : 0 < s.mass) :
    (773984 / 10^6 : ℝ) ≤ s.mass ^ (-(2:ℝ)/3) := by
  have h := coefficient_of_cover (c := mkRat 773984 (10^6)) D3.cutoff D3.covered (by decide +kernel) (by convert D3.rounded_power using 1 <;> decide +kernel) s hm
  calc
    _ = ((mkRat 773984 (10^6) : ℚ):ℝ) := by norm_num [Rat.mkRat_eq_div]
    _ ≤ _ := h

theorem dimension4 (s : ScalarState 4) (hm : 0 < s.mass) :
    (813901 / 10^6 : ℝ) ≤ s.mass ^ (-(2:ℝ)/4) := by
  have h := coefficient_of_cover (c := mkRat 813901 (10^6)) D4.cutoff D4.covered (by decide +kernel) (by convert D4.rounded_power using 1 <;> decide +kernel) s hm
  calc
    _ = ((mkRat 813901 (10^6) : ℚ):ℝ) := by norm_num [Rat.mkRat_eq_div]
    _ ≤ _ := h

theorem dimension5 (s : ScalarState 5) (hm : 0 < s.mass) :
    (842031 / 10^6 : ℝ) ≤ s.mass ^ (-(2:ℝ)/5) := by
  have h := coefficient_of_cover (c := mkRat 842031 (10^6)) D5.cutoff D5.covered (by decide +kernel) (by convert D5.rounded_power using 1 <;> decide +kernel) s hm
  calc
    _ = ((mkRat 842031 (10^6) : ℚ):ℝ) := by norm_num [Rat.mkRat_eq_div]
    _ ≤ _ := h

theorem dimension6 (s : ScalarState 6) (hm : 0 < s.mass) :
    (862862 / 10^6 : ℝ) ≤ s.mass ^ (-(2:ℝ)/6) := by
  have h := coefficient_of_cover (c := mkRat 862862 (10^6)) D6.cutoff D6.covered (by decide +kernel) (by convert D6.rounded_power using 1 <;> decide +kernel) s hm
  calc
    _ = ((mkRat 862862 (10^6) : ℚ):ℝ) := by norm_num [Rat.mkRat_eq_div]
    _ ≤ _ := h

theorem dimension7 (s : ScalarState 7) (hm : 0 < s.mass) :
    (878866 / 10^6 : ℝ) ≤ s.mass ^ (-(2:ℝ)/7) := by
  have h := coefficient_of_cover (c := mkRat 878866 (10^6)) D7.cutoff D7.covered (by decide +kernel) (by convert D7.rounded_power using 1 <;> decide +kernel) s hm
  calc
    _ = ((mkRat 878866 (10^6) : ℚ):ℝ) := by norm_num [Rat.mkRat_eq_div]
    _ ≤ _ := h

theorem dimension8 (s : ScalarState 8) (hm : 0 < s.mass) :
    (891590 / 10^6 : ℝ) ≤ s.mass ^ (-(2:ℝ)/8) := by
  have h := coefficient_of_cover (c := mkRat 891590 (10^6)) D8.cutoff D8.covered (by decide +kernel) (by convert D8.rounded_power using 1 <;> decide +kernel) s hm
  calc
    _ = ((mkRat 891590 (10^6) : ℚ):ℝ) := by norm_num [Rat.mkRat_eq_div]
    _ ≤ _ := h

theorem dimension9 (s : ScalarState 9) (hm : 0 < s.mass) :
    (901904 / 10^6 : ℝ) ≤ s.mass ^ (-(2:ℝ)/9) := by
  have h := coefficient_of_cover (c := mkRat 901904 (10^6)) D9.cutoff D9.covered (by decide +kernel) (by convert D9.rounded_power using 1 <;> decide +kernel) s hm
  calc
    _ = ((mkRat 901904 (10^6) : ℚ):ℝ) := by norm_num [Rat.mkRat_eq_div]
    _ ≤ _ := h

theorem dimension10 (s : ScalarState 10) (hm : 0 < s.mass) :
    (910437 / 10^6 : ℝ) ≤ s.mass ^ (-(2:ℝ)/10) := by
  have h := coefficient_of_cover (c := mkRat 910437 (10^6)) D10.cutoff D10.covered (by decide +kernel) (by convert D10.rounded_power using 1 <;> decide +kernel) s hm
  calc
    _ = ((mkRat 910437 (10^6) : ℚ):ℝ) := by norm_num [Rat.mkRat_eq_div]
    _ ≤ _ := h

theorem planar_comparisons : (2/3:ℚ) < 713446/10^6 ∧ (681188/10^6:ℚ) < 713446/10^6 := by decide +kernel

end Polya.R1
