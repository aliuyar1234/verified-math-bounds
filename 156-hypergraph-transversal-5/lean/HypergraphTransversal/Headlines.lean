import HypergraphTransversal.Reduction
import HypergraphTransversal.Terminal

namespace HypergraphTransversal

theorem transversal_ge5_elementary {n : Nat} (H : Hypergraph n) (hm : MinSize H 5) :
    ∃ T, T.Nodup ∧ IsTransversal H T ∧ 1425*T.length ≤ 369*n + 176*H.edges.length :=
  affine_of_degree_bound elementary_degree_five (by decide) (by decide) rfl elementary_line
    (by decide) H hm

theorem transversal_ge5_record (hBase : Deg4BaseFive) {n : Nat}
    (H : Hypergraph n) (hm : MinSize H 5) :
    ∃ T, T.Nodup ∧ IsTransversal H T ∧ 92625*T.length ≤ 23373*n + 11542*H.edges.length :=
  affine_of_degree_bound (five_degree_five hBase) (by decide) (by decide) rfl five_line
    (by decide) H hm

theorem transversal_ge6_record (hBase : Deg4BaseSix) {n : Nat}
    (H : Hypergraph n) (hm : MinSize H 6) :
    ∃ T, T.Nodup ∧ IsTransversal H T ∧ 1012662*T.length ≤ 226387*n + 112325*H.edges.length :=
  affine_of_degree_bound (six_degree_six hBase) (by decide) (by decide) rfl six_line
    (by decide) H hm

theorem total_domination_deg5_elementary {n : Nat} (G : SimpleGraph n)
    (hm : ∀ v, 5 ≤ graphDegree G v) :
    ∃ T, T.Nodup ∧ IsTotalDominating G T ∧ 285*T.length ≤ 109*n := by
  obtain ⟨T,ht,hc,h⟩ := graph_of_affine (k := 5) (Q := 1425) (A := 369) (B := 176)
    (fun H => transversal_ge5_elementary H) G hm
  exact ⟨T,ht,hc,by omega⟩

theorem total_domination_deg5_record (hBase : Deg4BaseFive) {n : Nat} (G : SimpleGraph n)
    (hm : ∀ v, 5 ≤ graphDegree G v) :
    ∃ T, T.Nodup ∧ IsTotalDominating G T ∧ 18525*T.length ≤ 6983*n := by
  obtain ⟨T,ht,hc,h⟩ := graph_of_affine (k := 5) (Q := 92625) (A := 23373) (B := 11542)
    (fun H => transversal_ge5_record hBase H) G hm
  exact ⟨T,ht,hc,by omega⟩

theorem total_domination_deg6_record (hBase : Deg4BaseSix) {n : Nat} (G : SimpleGraph n)
    (hm : ∀ v, 6 ≤ graphDegree G v) :
    ∃ T, T.Nodup ∧ IsTotalDominating G T ∧ 168777*T.length ≤ 56452*n := by
  obtain ⟨T,ht,hc,h⟩ := graph_of_affine (k := 6) (Q := 1012662) (A := 226387) (B := 112325)
    (fun H => transversal_ge6_record hBase H) G hm
  exact ⟨T,ht,hc,by omega⟩

end HypergraphTransversal

