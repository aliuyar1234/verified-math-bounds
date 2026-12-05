import Polya.FiniteDomain

noncomputable section
namespace Polya
open Set MeasureTheory Filter

/-- Certified numerators in millionths. The table theorem specifies the
dimension range in which these values apply. -/
def r1Numerator : ℕ → ℕ
  | 2 => 713446
  | 3 => 773984
  | 4 => 813901
  | 5 => 842031
  | 6 => 862862
  | 7 => 878866
  | 8 => 891590
  | 9 => 901904
  | 10 => 910437
  | _ => 0

theorem bounded_R1_table {n k : ℕ} (h₂ : 2≤n) (h₁₀ : n≤10)
    (d : DirichletFourierData n k) {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (s : EigenfunctionRealization d G) :
    (r1Numerator n:ℝ)/10^6 ≤ d.normalizedMass ^ (-(2:ℝ)/n) := by
  interval_cases n
  first | exact dirichlet_dimension2 d s
  all_goals first | exact dirichlet_dimension3 d s | exact dirichlet_dimension4 d s |
    exact dirichlet_dimension5 d s | exact dirichlet_dimension6 d s |
    exact dirichlet_dimension7 d s | exact dirichlet_dimension8 d s |
    exact dirichlet_dimension9 d s | exact dirichlet_dimension10 d s

theorem finite_measure_R1_table {n k : ℕ} (h₂ : 2≤n) (h₁₀ : n≤10) (Ω : Set (Frequency n))
    (hf : volume Ω ≠ ⊤) (hv : 0<volume.real Ω) (T : Type*) (cost : T → ℝ)
    (all : Set T) (ball : ℕ → Set T)
    (sub : ∀ R, ball R ⊆ all) (nested : Monotone ball)
    (ne : ∀ᶠ R in atTop, (ball R).Nonempty) (lb : BddBelow (cost '' all))
    (core : ∀ u ∈ all, ∀ ε : ℝ, 0<ε → ∃ R v, v ∈ ball R ∧ cost v < cost u+ε)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (bounded : ∀ᶠ (R : ℕ) in atTop, Nonempty (BoundedRealization n k
      (volume.real (Ω ∩ Metric.ball 0 (R:ℝ))) (minMax cost (ball R)) G)) :
    ((r1Numerator n:ℝ)/10^6)*weylScale n k (volume.real Ω) ≤ minMax cost all :=
  finite_domain_bound Ω hf hv T cost all ball sub nested ne lb core bounded (fun d s => bounded_R1_table h₂ h₁₀ d s)

end Polya

