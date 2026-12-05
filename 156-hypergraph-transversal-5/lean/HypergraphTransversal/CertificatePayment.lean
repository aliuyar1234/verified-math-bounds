import HypergraphTransversal.Profiles

namespace HypergraphTransversal.Profiles

theorem Row.pays {r : Row} {count gap : Nat} (h : r.certificate count gap)
    {p : Profile} (hp : p ∈ r.profiles) :
    r.denom * coverCost r.k r.D r.t p + gap ≤ r.payment p := by
  have hm := (List.min?_eq_some_iff.mp h.2).2 (r.surplus p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
  unfold Row.surplus at hm
  omega

end HypergraphTransversal.Profiles

