import Polya.DirichletBound
import Polya.R1Results

namespace Polya

theorem dirichlet_dimension2 {k : ℕ} (d : DirichletFourierData 2 k)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G) :
    (713446 / 10^6 : ℝ) ≤ d.normalizedMass ^ (-(2:ℝ)/2) := by
  have h := dirichlet_coefficient (c := mkRat 713446 (10^6)) R1.D2.cutoff R1.D2.covered (by decide +kernel)
    (by convert R1.D2.rounded_power using 1; decide +kernel) d s
  calc
    _ = ((mkRat 713446 (10^6) : ℚ):ℝ) := by norm_num [Rat.mkRat_eq_div]
    _ ≤ _ := h

theorem dirichlet_dimension3 {k : ℕ} (d : DirichletFourierData 3 k)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G) :
    (773984 / 10^6 : ℝ) ≤ d.normalizedMass ^ (-(2:ℝ)/3) := by
  have h := dirichlet_coefficient (c := mkRat 773984 (10^6)) R1.D3.cutoff R1.D3.covered (by decide +kernel)
    (by convert R1.D3.rounded_power using 1; decide +kernel) d s
  calc
    _ = ((mkRat 773984 (10^6) : ℚ):ℝ) := by norm_num [Rat.mkRat_eq_div]
    _ ≤ _ := h

theorem dirichlet_dimension4 {k : ℕ} (d : DirichletFourierData 4 k)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G) :
    (813901 / 10^6 : ℝ) ≤ d.normalizedMass ^ (-(2:ℝ)/4) := by
  have h := dirichlet_coefficient (c := mkRat 813901 (10^6)) R1.D4.cutoff R1.D4.covered (by decide +kernel)
    (by convert R1.D4.rounded_power using 1; decide +kernel) d s
  calc
    _ = ((mkRat 813901 (10^6) : ℚ):ℝ) := by norm_num [Rat.mkRat_eq_div]
    _ ≤ _ := h

theorem dirichlet_dimension5 {k : ℕ} (d : DirichletFourierData 5 k)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G) :
    (842031 / 10^6 : ℝ) ≤ d.normalizedMass ^ (-(2:ℝ)/5) := by
  have h := dirichlet_coefficient (c := mkRat 842031 (10^6)) R1.D5.cutoff R1.D5.covered (by decide +kernel)
    (by convert R1.D5.rounded_power using 1; decide +kernel) d s
  calc
    _ = ((mkRat 842031 (10^6) : ℚ):ℝ) := by norm_num [Rat.mkRat_eq_div]
    _ ≤ _ := h

theorem dirichlet_dimension6 {k : ℕ} (d : DirichletFourierData 6 k)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G) :
    (862862 / 10^6 : ℝ) ≤ d.normalizedMass ^ (-(2:ℝ)/6) := by
  have h := dirichlet_coefficient (c := mkRat 862862 (10^6)) R1.D6.cutoff R1.D6.covered (by decide +kernel)
    (by convert R1.D6.rounded_power using 1; decide +kernel) d s
  calc
    _ = ((mkRat 862862 (10^6) : ℚ):ℝ) := by norm_num [Rat.mkRat_eq_div]
    _ ≤ _ := h

theorem dirichlet_dimension7 {k : ℕ} (d : DirichletFourierData 7 k)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G) :
    (878866 / 10^6 : ℝ) ≤ d.normalizedMass ^ (-(2:ℝ)/7) := by
  have h := dirichlet_coefficient (c := mkRat 878866 (10^6)) R1.D7.cutoff R1.D7.covered (by decide +kernel)
    (by convert R1.D7.rounded_power using 1; decide +kernel) d s
  calc
    _ = ((mkRat 878866 (10^6) : ℚ):ℝ) := by norm_num [Rat.mkRat_eq_div]
    _ ≤ _ := h

theorem dirichlet_dimension8 {k : ℕ} (d : DirichletFourierData 8 k)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G) :
    (891590 / 10^6 : ℝ) ≤ d.normalizedMass ^ (-(2:ℝ)/8) := by
  have h := dirichlet_coefficient (c := mkRat 891590 (10^6)) R1.D8.cutoff R1.D8.covered (by decide +kernel)
    (by convert R1.D8.rounded_power using 1; decide +kernel) d s
  calc
    _ = ((mkRat 891590 (10^6) : ℚ):ℝ) := by norm_num [Rat.mkRat_eq_div]
    _ ≤ _ := h

theorem dirichlet_dimension9 {k : ℕ} (d : DirichletFourierData 9 k)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G) :
    (901904 / 10^6 : ℝ) ≤ d.normalizedMass ^ (-(2:ℝ)/9) := by
  have h := dirichlet_coefficient (c := mkRat 901904 (10^6)) R1.D9.cutoff R1.D9.covered (by decide +kernel)
    (by convert R1.D9.rounded_power using 1; decide +kernel) d s
  calc
    _ = ((mkRat 901904 (10^6) : ℚ):ℝ) := by norm_num [Rat.mkRat_eq_div]
    _ ≤ _ := h

theorem dirichlet_dimension10 {k : ℕ} (d : DirichletFourierData 10 k)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G) :
    (910437 / 10^6 : ℝ) ≤ d.normalizedMass ^ (-(2:ℝ)/10) := by
  have h := dirichlet_coefficient (c := mkRat 910437 (10^6)) R1.D10.cutoff R1.D10.covered (by decide +kernel)
    (by convert R1.D10.rounded_power using 1; decide +kernel) d s
  calc
    _ = ((mkRat 910437 (10^6) : ℚ):ℝ) := by norm_num [Rat.mkRat_eq_div]
    _ ≤ _ := h

end Polya
