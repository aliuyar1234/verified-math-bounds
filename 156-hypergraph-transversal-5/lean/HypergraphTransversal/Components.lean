import HypergraphTransversal.ComponentSplit
import HypergraphTransversal.Relabel

namespace HypergraphTransversal

theorem degreeBound_of_connected {k D q : Nat} (w : Nat → Nat) (w0 : w 0 = 0)
    (mono : ∀ i j, i ≤ j → j ≤ D → w i ≤ w j)
    (base : ∀ {n} (H : Hypergraph n), Uniform H k → MaxDegree H D → IsSimple H → Connected H →
      ∃ T, T.Nodup ∧ IsTransversal H T ∧ q*T.length ≤ potential H w) : DegreeBound k D q w := by
  intro n H hu hd
  have simpleMax : MaxDegree (simplePart H) D :=
    fun v => Nat.le_trans (simplePart_degree_le H v) (hd v)
  obtain ⟨T,ht,hT,hb⟩ := bound_by_components w0 (fun K => compact_connected_bound @base K)
    (simplePart H) (simplePart_uniform hu) simpleMax (simplePart_simple H)
  exact ⟨T,ht,simplePart_cover hT, Nat.le_trans hb (simplePart_potential_le H w hd mono)⟩

end HypergraphTransversal
