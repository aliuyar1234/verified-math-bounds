import HypergraphTransversal.Defs

namespace HypergraphTransversal

def Active (H : Hypergraph n) (x : Fin n) : Prop := ∃ e ∈ H.edges, x ∈ e

/-- Membership in a closed set is constant along each hyperedge. -/
def Closed (H : Hypergraph n) (p : Fin n → Prop) : Prop :=
  ∀ e ∈ H.edges, ∀ x ∈ e, ∀ y ∈ e, p x → p y

/-- The non-isolated vertices cannot be separated by a closed cut. -/
def SupportConnected (H : Hypergraph n) : Prop :=
  H.edges ≠ [] ∧ ∀ p : Fin n → Prop, Closed H p →
    (∀ x, Active H x → p x) ∨ (∀ x, Active H x → ¬ p x)

def Connected (H : Hypergraph n) : Prop := SupportConnected H ∧ ∀ x, Active H x

end HypergraphTransversal
