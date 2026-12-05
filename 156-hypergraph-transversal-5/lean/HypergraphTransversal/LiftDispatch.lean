import HypergraphTransversal.LiftingCore
import HypergraphTransversal.Packing
import HypergraphTransversal.Payments

namespace HypergraphTransversal

/-- The uniform lifting step needs a local cover only on a clique in which
    every vertex passes the repeat test. -/
def CliquePayment (r : Profiles.Row) : Prop :=
  ∀ {n} (H : Hypergraph n) (C : List (Fin n)), Uniform H r.k → C.Nodup →
    C ⊆ highList H r.D → C.length = r.t → Packing.Clique (share H) C →
    (∀ x ∈ C, repeats H r.k r.D x ≤ (r.D*(r.k-1)+1-r.t)/2) →
    ∃ T, CoversIncident H C T ∧ r.denom*T.length ≤ r.t*r.weight +
      (r.k*(H.edges.length-(residual H C).edges.length)-r.D*r.t)*r.step

theorem lift_with_clique_payment (r : Profiles.Row) (scale prev : Nat) (w : Nat → Nat)
    (hD : 0 < r.D) (ht : 2 ≤ r.t) (htM : r.t ≤ r.D*(r.k-1)+1)
    (hw : LiftWeights r scale prev w) (clique : CliquePayment r)
    (hb : DegreeBound r.k (r.D-1) (r.denom*scale) w) :
    DegreeBound r.k r.D (r.denom*scale) w := by
  apply lift_from_moves hb
  intro n H hu hm hex
  obtain ⟨x,hx⟩ := hex
  by_cases repeatCase : ∃ v, degree H v = r.D ∧
      r.D*(r.k-1)+2-r.t ≤ 2*repeats H r.k r.D v
  · obtain ⟨v,hv,hr⟩ := repeatCase
    exact ⟨[v],[v], residual_strict (by simp) (by omega : 0 < degree H v),
      fun _ _ h => h, by simpa using pay_repeat hw hu hm v hv hr⟩
  · let X := highList H r.D
    have Xne : X ≠ [] := by
      have hh : x ∈ X := mem_highList.mpr hx
      intro he
      simp [he] at hh
    have nX : X.Nodup := (List.nodup_finRange n).filter _
    have degree_cap (v : Fin n) (hv : v ∈ X) :
        (X.filter (share H v)).length ≤ r.D*(r.k-1) := by
      have sub : X.Sublist (List.finRange n) := List.filter_sublist
      have h := neighborCount_le_slots hu v
      rw [mem_highList.mp hv] at h
      exact Nat.le_trans ((sub.filter _).length_le) h
    obtain hC | hS := Packing.packing_or_clique X nX Xne (share H) (share_symm H)
      (r.D*(r.k-1)) r.t ht degree_cap
    · obtain ⟨C,hn,hs,hl,hcl⟩ := hC
      have low (v : Fin n) (hv : v ∈ C) :
          repeats H r.k r.D v ≤ (r.D*(r.k-1)+1-r.t)/2 := by
        have h := mem_highList.mp (hs hv)
        have no : ¬r.D*(r.k-1)+2-r.t ≤ 2*repeats H r.k r.D v :=
          fun yes => repeatCase ⟨v,h,yes⟩
        omega
      obtain ⟨T,hit,paid⟩ := clique H C hu hn hs hl hcl low
      obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos (l := C) (by omega)
      have hd := mem_highList.mp (hs hv)
      exact ⟨C,T,residual_strict hv (by omega),hit,pay_clique hw hu hm hn hs hl T.length paid⟩
    · obtain ⟨S,hn,hs,ne,ind,pack⟩ := hS
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil S ne
      have hd := mem_highList.mp (hs hv)
      exact ⟨S,S,residual_strict hv (by omega),fun _ _ h => h,
        pay_pack hw hu hm hn hs ind pack (by omega)⟩

end HypergraphTransversal
