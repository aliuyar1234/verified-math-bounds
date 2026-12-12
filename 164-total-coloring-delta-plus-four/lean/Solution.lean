module

public import TotalColoring

public section

/-!
# Proofs of the five total-coloring statements

This entry point uses the definitions and proofs from the library. It does
not import Challenge. Both entry points expose the same names.
-/

noncomputable section
namespace TotalColoring
open scoped Classical

variable {V : Type*}

namespace Results

/-- Lemma U. With pairwise disjoint option sets of size at least two, select
one option per row and solve the activation equation (U1) simultaneously.
The set B of active choices is written as the image f '' A. -/
theorem lemmaU [Fintype V] (m : V → V) (hm : Function.Involutive m) (X : Set V)
    (Y : V → Set V) (two : ∀ a ∈ X, ∃ l r, l ∈ Y a ∧ r ∈ Y a ∧ l ≠ r)
    (uniq : ∀ ⦃a b y⦄, a ∈ X → b ∈ X → y ∈ Y a → y ∈ Y b → a = b)
    (avoid : ∀ a ∈ X, ∀ y ∈ Y a, y ≠ a ∧ m y ≠ a) :
    ∃ (f : V → V) (A : Set V), A ⊆ X ∧ (∀ a ∈ X, f a ∈ Y a ∧ f a ≠ a ∧ m (f a) ≠ a) ∧
      ∀ x ∈ X, x ∈ A ↔ x ∉ f '' A ∧ (m x = x ∨ m x ∈ f '' A) := by
  exact Selection.simultaneous m hm X Y two uniq avoid

/-- Vizing's theorem for every finite simple graph, including the empty graph. -/
theorem vizing_edge_coloring [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ ψ : G.edgeSet → Fin (G.maxDegree + 1), IsProperEdgeColoring G ψ := by
  exact Edges.vizing G

/-- Theorem U with support and count. The first q colors are numbered 0 to q−1.
Every edge given a fresh color is charged to a distinct endpoint in Z. -/
theorem theoremU_extension_support [Fintype V] (G : SimpleGraph V) {q : ℕ} (_hq : 1 ≤ q)
    (ψ : G.edgeSet → Fin q) (φ : V → Fin (q + 3))
    (hψ : IsProperEdgeColoring G ψ) (hφ : IsProperVertexColoring G φ) :
    ∃ ψ' : G.edgeSet → Fin (q + 3), IsProperTotalColoring G φ ψ' ∧
      let Z := conflictVertices G ψ φ
      let extra := Finset.univ.filter fun e : G.edgeSet => q ≤ (ψ' e).val
      (∀ e : G.edgeSet, (∀ v ∈ e.val, v ∉ Z) → ψ' e = (ψ e).castAdd 3) ∧
      (∃ charge : ↥extra ↪ ↥Z, ∀ e, (charge e).val ∈ e.val.val) ∧ extra.card ≤ Z.card := by
  have conflict (a) (e : G.edgeSet) (ha : a ∈ e.val) (eq : (ψ e).val = (φ a).val) :
      a ∈ conflictVertices G ψ φ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, ha, eq⟩
  obtain ⟨ψ', edges, endpoints, fixed, count⟩ :=
    Construction.extend G ψ φ hψ hφ (conflictVertices G ψ φ) conflict
  exact ⟨ψ', ⟨hφ, edges, endpoints⟩, fixed, count⟩

/-- Theorem U. Every prescribed proper vertex coloring extends, unchanged. -/
theorem theoremU_extension [Fintype V] (G : SimpleGraph V) {q : ℕ} (hq : 1 ≤ q)
    (ψ : G.edgeSet → Fin q) (φ : V → Fin (q + 3))
    (hψ : IsProperEdgeColoring G ψ) (hφ : IsProperVertexColoring G φ) :
    ∃ ψ' : G.edgeSet → Fin (q + 3), IsProperTotalColoring G φ ψ' := by
  obtain ⟨ψ', total, _⟩ := theoremU_extension_support G hq ψ φ hψ hφ
  exact ⟨ψ', total⟩

/-- Every finite simple graph of maximum degree Δ has a total coloring with Δ+4 colors. -/
theorem total_coloring_le_maxDegree_add_four [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ (φ : V → Fin (G.maxDegree + 4)) (ψ : G.edgeSet → Fin (G.maxDegree + 4)),
      IsProperTotalColoring G φ ψ := by
  obtain ⟨ψ, hψ⟩ := vizing_edge_coloring G
  obtain ⟨φ, hφ⟩ := Vizing.vertices (k := G.maxDegree + 4) G (by omega)
  exact ⟨φ, theoremU_extension G (Nat.succ_pos _) ψ φ hψ hφ⟩

end Results
end TotalColoring
