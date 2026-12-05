import ShortestCycleCover.CircuitWalk
import ShortestCycleCover.CubicCyc4

namespace ShortestCycleCover.Graph

theorem nodup_of_cover [DecidableEq α] (actual xs : List α) (nd : actual.Nodup) (sub : actual ⊆ xs)
    (len : xs.length=actual.length) : xs.Nodup := by
  have prune (ls : List α) : ∃ t : List α, t.Sublist ls ∧ t.Nodup ∧ ls ⊆ t := by
    induction ls with
    | nil => exact ⟨[],.slnil,by simp,fun _ h => h⟩
    | cons a ls ih =>
      obtain ⟨t,inc,distinct,cover⟩ := ih
      by_cases existsAlready : a ∈ t
      · exact ⟨t,inc.cons a,distinct,fun _ h => (List.mem_cons.mp h).elim (fun eq => eq ▸ existsAlready) (fun h => cover h)⟩
      · exact ⟨a::t,inc.cons_cons a,List.nodup_cons.mpr ⟨existsAlready,distinct⟩,fun _ h =>
          (List.mem_cons.mp h).elim (fun eq => List.mem_cons.mpr (Or.inl eq)) (fun h => List.mem_cons_of_mem _ (cover h))⟩
  obtain ⟨t,inc,distinct,all⟩ := prune xs
  have lo := nd.length_le_of_subset (fun _ h => all (sub h))
  have hi := inc.length_le
  have eq := inc.eq_of_length (by omega)
  exact eq ▸ distinct

theorem list_of_five (ls : List α) (h : ls.length=5) : ∃ a b c d e, ls=[a,b,c,d,e] := by
  match ls with
  | [a,b,c,d,e] => exact ⟨a,b,c,d,e,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at h

theorem EdgeWalk.uncons {G : Graph} {a b : G.Vertex} {e : G.Edge} {es : List G.Edge}
    (walk : G.EdgeWalk a b (e::es)) : ∃ w, G.Across e a w ∧ G.EdgeWalk w b es := by
  cases walk with | cons step rest => exact ⟨_,step,rest⟩

theorem EdgeWalk.nil_end {G : Graph} {a b : G.Vertex} (walk : G.EdgeWalk a b []) : a=b := by cases walk; rfl

def fiveValues (a b c d e : α) (i : Fin 5) : α :=
  [a,b,c,d,e][i.val]'(by simp)

theorem five_values_list (a b c d e : α) : (List.finRange 5).map (fiveValues a b c d e)=[a,b,c,d,e] := rfl

theorem five_values_unique (a b c d e : α) (nd : [a,b,c,d,e].Nodup) (i j : Fin 5)
    (eq : fiveValues a b c d e i=fiveValues a b c d e j) : i=j :=
  Fin.ext (nd.getElem_inj.mp eq)

def next5 (i : Fin 5) : Fin 5 := ⟨(i.val+1)%5,Nat.mod_lt _ (by decide)⟩

structure PentagonRing (G : Graph) (C : G.Mask) where
  node : Fin 5 → G.Vertex
  edge : Fin 5 → G.Edge
  uniqueNode : ∀ i j, node i=node j → i=j
  uniqueEdge : ∀ i j, edge i=edge j → i=j
  spans : ∀ i, G.Across (edge i) (node i) (node (next5 i))
  edges : ∀ e, C e=true ↔ ∃ i, edge i=e
  nodes : ∀ v, G.verticesOf C v=true ↔ ∃ i, node i=v

theorem pentagon_ring {G : Graph} (C : G.Mask) (pent : G.Pentagon C) : Nonempty (PentagonRing G C) := by
  obtain ⟨a,es,closed,unique,mask,len⟩ := circuit_walk C pent.1
  obtain ⟨ia,ib,ic,id,ie,rfl⟩ := list_of_five es (len.trans pent.2)
  obtain ⟨b,ab,wb⟩ := closed.uncons
  obtain ⟨c,bc,wc⟩ := wb.uncons
  obtain ⟨d,cd,wd⟩ := wc.uncons
  obtain ⟨e,de,we⟩ := wd.uncons
  obtain ⟨last,ea,endpt⟩ := we.uncons
  have eq := endpt.nil_end
  subst last
  let ns := fiveValues a b c d e
  let es := fiveValues ia ib ic id ie
  have span (i : Fin 5) : G.Across (es i) (ns i) (ns (next5 i)) := by
    obtain ⟨i,h⟩ := i
    match i with
    | 0 => exact ab
    | 1 => exact bc
    | 2 => exact cd
    | 3 => exact de
    | 4 =>
      change G.Across ie e (ns (next5 4)); rw [show next5 4=0 by decide]; exact ea
    | n+5 => omega
  have em (i : G.Edge) : C i=true ↔ ∃ j, es j=i := by
    rw [← mask]; change decide (i ∈ [ia,ib,ic,id,ie])=true ↔ _
    rw [decide_eq_true_eq,← five_values_list ia ib ic id ie,List.mem_map]
    simp only [List.mem_finRange,true_and,es]
  have nm (v : G.Vertex) : G.verticesOf C v=true ↔ ∃ i, ns i=v := by
    constructor
    · intro h
      obtain ⟨u,cu,hit⟩ := incident_exists C v (of_decide_eq_true h)
      obtain ⟨j,rfl⟩ := (em u).mp cu
      have ends := span j
      rcases (show G.tail (es j)=v ∨ G.head (es j)=v by simpa [incident] using hit) with l|r <;>
        rcases ends with ends|ends
      · exact ⟨j,ends.1.symm.trans l⟩
      · exact ⟨next5 j,ends.1.symm.trans l⟩
      · exact ⟨next5 j,ends.2.symm.trans r⟩
      · exact ⟨j,ends.2.symm.trans r⟩
    · rintro ⟨i,rfl⟩
      have h := G.internal_edges C (es i) ((em _).mpr ⟨i,rfl⟩)
      rcases span i with ⟨ta,_⟩|⟨_,ha⟩
      · exact ta ▸ h.1
      · exact ha ▸ h.2
  have subset : G.vertices.filter (G.verticesOf C) ⊆ [a,b,c,d,e] := by
    intro v hv; obtain ⟨i,hi⟩ := (nm v).mp (List.mem_filter.mp hv).2
    rw [← five_values_list a b c d e]
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,hi⟩
  have size := (G.circuit_order C pent.1).trans pent.2
  have nd := nodup_of_cover _ _ (List.filter_sublist.nodup (List.nodup_finRange _)) subset (by simp [size])
  exact ⟨⟨ns,es,five_values_unique a b c d e nd,five_values_unique ia ib ic id ie unique,span,em,nm⟩⟩

end ShortestCycleCover.Graph
