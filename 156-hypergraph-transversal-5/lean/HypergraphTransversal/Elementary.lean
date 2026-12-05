import HypergraphTransversal.Weights
import HypergraphTransversal.DegreeTwo
import HypergraphTransversal.LiftingCore
import HypergraphTransversal.PaymentCore

namespace HypergraphTransversal

/-- The selected vertex pays 627 units. The twelve other incidences
    each pay at least 114 further units. -/
theorem elementary_degree_three_payment {H : Hypergraph n} (hu : Uniform H 5)
    (hd : MaxDegree H 3) {v : Fin n} (hv : degree H v = 3) :
    potential (residual H [v]) elementaryWeight + 1995 ≤ potential H elementaryWeight := by
  have hm : ∀ i j, i ≤ j → j ≤ 3 →
      elementaryWeight i + 114*(j-i) ≤ elementaryWeight j := by
    intro i j hi hj
    exact (by decide : ∀ a b : Fin 4, a.val ≤ b.val →
        elementaryWeight a + 114*(b.val-a.val) ≤ elementaryWeight b)
      ⟨i,by omega⟩ ⟨j,by omega⟩ hi
  have pay := payment_basic hu hd (show [v].Nodup by simp) (by simpa using hv) rfl hm
  have deleted := residual_single_length H v
  have diff : H.edges.length - (residual H [v]).edges.length = 3 := by omega
  simpa [diff,elementaryWeight] using pay

theorem elementary_degree_three : DegreeBound 5 3 1995 elementaryWeight := by
  apply lift_from_moves (elementary_base_scaled elementary_degree_two)
  intro n H hu hd ex
  obtain ⟨v,hv⟩ := ex
  refine ⟨[v],[v],residual_strict (by simp) (show 0 < degree H v by omega),
    fun _ _ h => h, ?_⟩
  simpa [Nat.add_comm] using elementary_degree_three_payment hu hd hv

end HypergraphTransversal
