import ShortestCycleCover.ShortNeighbors
import ShortestCycleCover.PentagonRing

namespace ShortestCycleCover.Graph

theorem Across.incidences {G : Graph} {e : G.Edge} {a b : G.Vertex} (h : G.Across e a b) (v : G.Vertex) :
    G.incidences v e=(decide (a=v)).toNat+(decide (b=v)).toNat := by
  rcases h with ⟨ta,hd⟩|⟨ta,hd⟩ <;> simp [Graph.incidences,ta,hd,Nat.add_comm]

theorem Across.side_eq {G : Graph} {e : G.Edge} {a b : G.Vertex} (h : G.Across e a b)
    (S : G.Vertex → Bool) (uncut : G.cut S e=false) : S a=S b := by
  rcases h with ⟨ta,hd⟩|⟨ta,hd⟩ <;> simp only [cut,ta,hd] at uncut <;> cases x : S a <;> cases y : S b <;> simp_all

theorem list_degree {G : Graph} (es : List G.Edge) (nd : es.Nodup) (v : G.Vertex) :
    G.degree (edgeListMask es) v=nsum es (G.incidences v) := by
  have perm : (G.edges.filter (edgeListMask es)).Perm es := by
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup (List.nodup_finRange _)) nd).mpr
    intro e; simp [edgeListMask]
  rw [← nsum_perm perm,sum_filter]; rfl

/-- Five distinct vertices joined in cyclic order define a circuit, including
    in a multigraph with other edges, chords, and other vertices. -/
theorem five_cycle {G : Graph} {a b c d t : G.Vertex} {u v w x y : G.Edge}
    (nd : [a,b,c,d,t].Nodup) (ab : G.Across u a b) (bc : G.Across v b c) (cd : G.Across w c d)
    (dt : G.Across x d t) (ta : G.Across y t a) : G.Pentagon (edgeListMask [u,v,w,x,y]) := by
  let es := [u,v,w,x,y]
  let vs := [a,b,c,d,t]
  have en : es.Nodup := by
    simp only [es,List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false,not_or,List.nodup_nil,and_true]
    simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false,not_or,List.nodup_nil,and_true] at nd
    unfold Across at ab bc cd dt ta; grind (splits := 64)
  have degree (z : G.Vertex) : G.degree (edgeListMask es) z=2*(decide (z ∈ vs)).toNat := by
    rw [list_degree es en]
    have eq (s : G.Vertex) : (decide (s=z)).toNat=if z=s then 1 else 0 := by by_cases h : s=z <;> simp [h,Ne.symm (a:=s) (b:=z)]
    have pick := nsum_pick vs nd z (fun _ => 1)
    have sum : nsum vs (fun s => (decide (s=z)).toNat)=(decide (z ∈ vs)).toNat := by
      rw [nsum_congr vs (fun s _ => eq s),pick]
      by_cases h : z ∈ vs <;> simp [h]
    simp only [es,nsum_cons,nsum_nil,Nat.add_zero,ab.incidences,bc.incidences,cd.incidences,dt.incidences,ta.incidences]
    simp only [vs,nsum_cons,nsum_nil,Nat.add_zero] at sum
    change _=2*(decide (z ∈ [a,b,c,d,t])).toNat
    omega
  have size := edge_list_size es en
  have five : G.size (edgeListMask es)=5 := size
  change G.Pentagon (edgeListMask es)
  refine ⟨⟨by omega,fun z => ?_,?_⟩,five⟩
  · rw [degree]; cases decide (z ∈ vs) <;> decide
  · intro S closed
    have same {e : G.Edge} {z z' : G.Vertex} (inc : G.Across e z z') (he : e ∈ es) :
        S z=S z' := inc.side_eq S (closed e (decide_eq_true he))
    have ea := same ab (by simp [es])
    have eb := same bc (by simp [es])
    have ec := same cd (by simp [es])
    have ed := same dt (by simp [es])
    have all (z : G.Vertex) (two : G.degree (edgeListMask es) z=2) : S z=S a := by
      have deg := degree z
      have mem : z ∈ vs := by by_cases h : z ∈ vs <;> simp_all
      have options : z=a ∨ z=b ∨ z=c ∨ z=d ∨ z=t := by simpa [vs] using mem
      grind
    cases hv : S a with
    | false => exact Or.inr (fun z hz => (all z hz).trans hv)
    | true => exact Or.inl (fun z hz => (all z hz).trans hv)

end ShortestCycleCover.Graph
