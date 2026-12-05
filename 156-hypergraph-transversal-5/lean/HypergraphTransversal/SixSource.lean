import HypergraphTransversal.SixPacking

namespace HypergraphTransversal

/-- Henning and Yeo, Theorem 2 (2025), on six-uniform hypergraphs with indexed edges.
    Existence of a cover with the displayed bound is the minimum-size formulation. -/
def HenningYeo2025Theorem2 : Prop :=
  ∀ {n} (H : Hypergraph n), Uniform H 6 → MaxDegree H 4 →
    ∃ T, T.Nodup ∧ IsTransversal H T ∧
      28*T.length ≤ 4*n + 6*H.edges.length + 2*Six.sbCount H + Six.sbOne H

theorem six_connected_of_henningYeo2025 (published : HenningYeo2025Theorem2)
    (H : Hypergraph n) (hu : Uniform H 6) (hd : MaxDegree H 4) (hc : Connected H) :
    ∃ T, T.Nodup ∧ IsTransversal H T ∧ 252*T.length ≤ potential H Six.weight := by
  by_cases hex : ∃ B, SBBlock.Isolated H B
  · obtain ⟨B,hB⟩ := hex
    exact Six.isolated_component hu hc B hB
  · obtain ⟨T,ht,hcover,hb⟩ := published H hu hd
    refine ⟨T,ht,hcover,?_⟩
    rw [Six.sbCount_zero hex] at hb
    have h9 := Six.nine_sbOne_le H
    rw [Six.potential_identity H hu hd (fun v => by simpa [degree, Active] using hc.2 v)]
    omega

end HypergraphTransversal

