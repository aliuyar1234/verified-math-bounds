module

public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-! # Vertex, edge and total colorings of a simple graph -/

noncomputable section
namespace TotalColoring
open scoped Classical

variable {V : Type*} {k q : ℕ}

/-- The two vertices of every edge have different colors. -/
def IsProperVertexColoring (G : SimpleGraph V) (φ : V → Fin k) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → φ u ≠ φ v

/-- Distinct edges sharing a vertex have different colors. -/
def IsProperEdgeColoring (G : SimpleGraph V) (ψ : G.edgeSet → Fin k) : Prop :=
  ∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ e.val ∧ v ∈ f.val) → ψ e ≠ ψ f

/-- Vertex and edge colorings are proper, and every edge differs from each endpoint. -/
def IsProperTotalColoring (G : SimpleGraph V) (φ : V → Fin k) (ψ : G.edgeSet → Fin k) : Prop :=
  IsProperVertexColoring G φ ∧ IsProperEdgeColoring G ψ ∧
  ∀ e : G.edgeSet, ∀ v, v ∈ e.val → ψ e ≠ φ v

/-- The vertices whose prescribed color occurs on an original incident edge. -/
def conflictVertices [Fintype V] (G : SimpleGraph V) (ψ : G.edgeSet → Fin q)
    (φ : V → Fin (q + 3)) : Finset V :=
  Finset.univ.filter fun v => ∃ e : G.edgeSet, v ∈ e.val ∧ (ψ e).val = (φ v).val

end TotalColoring
