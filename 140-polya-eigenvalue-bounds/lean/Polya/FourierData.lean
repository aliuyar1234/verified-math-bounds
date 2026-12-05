import Polya.Coordinates
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian

noncomputable section
namespace Polya
open MeasureTheory Filter Topology
open scoped ComplexConjugate

abbrev Frequency (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Normalized bounded-domain spectral data. Frequencies use ordinary Lebesgue
measure; the constant κ absorbs the Fourier normalization. The fields state
the coordinate sum rules and the three entrywise Plancherel identities.
No field assumes a dual bound or feasibility of a numerical program. -/
structure DirichletFourierData (n k : ℕ) where
  domain : Set (Frequency n)
  isOpen_domain : IsOpen domain
  bounded_domain : Bornology.IsBounded domain
  positive_volume : 0 < volume.real domain
  index_pos : 0 < k
  dimension_pos : 0 < n
  coords : Coordinates (Fin k) ℕ
  dimension_eq : coords.dim = n
  eigen_pos : ∀ i, 0 < coords.x i
  normalized : ∃ i, coords.x i = 1
  tail_finite : ∀ t : ℝ, {i | coords.y i ≤ t}.Finite
  /-- Counting-function Weyl asymptotic for the complete Dirichlet spectrum. -/
  weyl : Tendsto (fun t : ℝ =>
    ((Nat.card {i : Fin k // coords.x i ≤ t} + Nat.card {i : ℕ // coords.y i ≤ t} : ℕ):ℝ) /
      t^((n:ℝ)/2)) atTop (𝓝 (volume.real (Metric.ball (0 : Frequency n) 1) *
        volume.real domain / (2*Real.pi)^n))
  A : Fin n → Matrix (Fin k) (Fin k) ℂ
  hermitian : ∀ j, (A j).IsHermitian
  coordinate_pairing : ∀ i l, coords.weight i l = ∑ j, ‖A j l i‖^2
  z : Frequency n → Fin k → ℂ
  κ : ℝ
  normalization : κ = (2*Real.pi)^n / volume.real domain
  mass_integrable : ∀ i l, Integrable (fun ξ => z ξ i * conj (z ξ l))
  current_integrable : ∀ j i l, Integrable (fun ξ => (ξ j : ℂ)*z ξ i*conj (z ξ l))
  kinetic_integrable : ∀ i l, Integrable (fun ξ => (‖ξ‖^2 : ℝ)*z ξ i*conj (z ξ l))
  mass_identity : ∀ i l, ∫ ξ, z ξ i * conj (z ξ l) = if i=l then (κ : ℂ) else 0
  current_identity : ∀ j i l, ∫ ξ, (ξ j : ℂ)*z ξ i*conj (z ξ l) = (κ : ℂ)*A j i l
  kinetic_identity : ∀ i l, ∫ ξ, (‖ξ‖^2 : ℝ)*z ξ i*conj (z ξ l) =
    if i=l then (κ*coords.x i : ℝ) else 0

end Polya
