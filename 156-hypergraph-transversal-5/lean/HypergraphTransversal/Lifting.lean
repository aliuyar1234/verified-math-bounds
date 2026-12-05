import HypergraphTransversal.LiftDispatch
import HypergraphTransversal.CliqueCover

namespace HypergraphTransversal

theorem lift_degree (r : Profiles.Row) (scale prev : Nat) (w : Nat → Nat)
    (hD : 0 < r.D) (ht : 2 ≤ r.t) (htM : r.t ≤ r.D*(r.k-1)+1)
    (hw : LiftWeights r scale prev w) {count gap : Nat} (hc : r.certificate count gap)
    (hb : DegreeBound r.k (r.D-1) (r.denom*scale) w) :
    DegreeBound r.k r.D (r.denom*scale) w := by
  intro m G hGu hGd
  refine lift_with_clique_payment r scale prev w hD ht htM hw ?_ hb G hGu hGd
  intro n H C hu hn hs hl hcl hr
  obtain ⟨T,_,_,covered,paid⟩ := Clique.clique_cover r H C hc hu hn hs hl hcl hr
  exact ⟨T,covered,paid⟩

end HypergraphTransversal
