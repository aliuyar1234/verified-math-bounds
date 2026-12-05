import HypergraphTransversal.Matching
import HypergraphTransversal.MatchingCover
import HypergraphTransversal.MatchingDuality
import HypergraphTransversal.TwoIncidence
import HypergraphTransversal.TwoPotential

namespace HypergraphTransversal

theorem elementary_degree_two : DegreeBound 5 2 35 (fun i => [0,7,9][i]?.getD 0) := by
  intro n H hu hd
  obtain ⟨M,hembed,hends,hseven⟩ :=
    Matching.exists_matching (Two.shared H) (Two.shared_loopless H) (Two.shared_degree hu)
  obtain ⟨T,ht,hc,hsize⟩ := Two.matching_cover hu M hends
    (fun p hp => Two.shared_witness H p (hembed hp))
  refine ⟨T,ht,hc,?_⟩
  change 35 * T.length ≤ potential H Two.weight
  have payment := Two.potential_identity H hu hd
  rw [← Two.shared_length H] at payment
  omega

end HypergraphTransversal
