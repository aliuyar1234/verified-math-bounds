import Hadwiger.Normalization
import Hadwiger.Contacts

open Set

namespace Hadwiger

/-- Translated unit chords in a unit cube, oriented so every lower contact
has a tangent direction parallel to its facet. -/
structure Position (K : Set Row) where
  cube : K ⊆ Cube 1
  low : Fin 4 → Row
  lower : ∀ i, low i ∈ K
  upper : ∀ i, low i + Pi.single i 1 ∈ K
  regular : ∀ i, ¬ Sharp K (low i) i

def Position.high {K : Set Row} (p : Position K) (i : Fin 4) : Row := p.low i + Pi.single i 1

theorem Position.low_zero {K : Set Row} (p : Position K) (i : Fin 4) : p.low i i = 0 := by
  have h := (p.cube (p.upper i) i).2
  simp at h
  exact le_antisymm h (p.cube (p.lower i) i).1

theorem Position.high_one {K : Set Row} (p : Position K) (i : Fin 4) : p.high i i = 1 := by
  simp [Position.high,p.low_zero i]

theorem Position.chords {K : Set Row} (p : Position K) : AxisChords K :=
  ⟨p.low,fun i => ⟨p.lower i,p.upper i⟩⟩

end Hadwiger
