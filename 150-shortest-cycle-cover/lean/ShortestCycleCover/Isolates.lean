import ShortestCycleCover.GeneralLog

namespace ShortestCycleCover.Graph

def usedVertices (G : Graph) := G.vertices.filter (fun v => decide (0<G.wholeDegree v))

theorem mem_used {G : Graph} {v : G.Vertex} : v ∈ G.usedVertices ↔ 0<G.wholeDegree v := by
  simp [usedVertices,vertices]

def usedIndex (G : Graph) (v : G.Vertex) (h : 0<G.wholeDegree v) : Fin G.usedVertices.length :=
  ⟨G.usedVertices.idxOf v,List.idxOf_lt_length_of_mem (mem_used.mpr h)⟩

theorem used_get (G : Graph) (v : G.Vertex) (h : 0<G.wholeDegree v) :
    G.usedVertices.get (G.usedIndex v h)=v := List.getElem_idxOf _

theorem used_index_eq (G : Graph) (v : G.Vertex) (h : 0<G.wholeDegree v) (i : Fin G.usedVertices.length) :
    G.usedIndex v h=i ↔ v=(G.usedVertices.get i) := by
  constructor
  · rintro rfl; exact (G.used_get v h).symm
  · intro eq; apply Fin.ext
    have nd : G.usedVertices.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
    change G.usedVertices.idxOf v=i.val
    rw [eq]; exact nd.idxOf_getElem _ _

abbrev withoutIsolates (G : Graph) : Graph where
  n := G.usedVertices.length
  m := G.m
  tail e := G.usedIndex (G.tail e) (G.degree_hits_end (P:=fun _ => true) (e:=e) rfl).1
  head e := G.usedIndex (G.head e) (G.degree_hits_end (P:=fun _ => true) (e:=e) rfl).2

theorem used_degree (G : Graph) (f : G.Mask) (i : G.withoutIsolates.Vertex) :
    G.withoutIsolates.degree f i=G.degree f (G.usedVertices.get i) := by
  unfold degree
  change nsum G.edges _=nsum G.edges _
  apply nsum_congr; intro e _
  simp [withoutIsolates,used_index_eq]

theorem used_even (G : Graph) (f : G.Mask) : G.withoutIsolates.Even f ↔ G.Even f := by
  rw [G.withoutIsolates.even_iff_degree f,G.even_iff_degree f]; constructor
  · intro h v
    by_cases active : 0<G.wholeDegree v
    · have eq := h (G.usedIndex v active)
      simpa only [used_degree,used_get] using eq
    · have lim := complement_degree f v
      change _+G.degree f v=G.wholeDegree v at lim; omega
  · intro h i; rw [used_degree]; exact h _

theorem used_bridgeless (G : Graph) (br : G.Bridgeless) : G.withoutIsolates.Bridgeless := by
  intro S
  let U := fun v => if h : 0<G.wholeDegree v then S (G.usedIndex v h) else false
  have eq : G.withoutIsolates.cut S=G.cut U := by
    funext e
    have hits := G.degree_hits_end (P:=fun _ => true) (e:=e) rfl
    simp [U,cut,show 0<G.wholeDegree (G.tail e) from hits.1,show 0<G.wholeDegree (G.head e) from hits.2]
  rw [eq]; exact br U

theorem used_minimum_two (G : Graph) (br : G.Bridgeless) (v : G.withoutIsolates.Vertex) :
    2≤G.withoutIsolates.wholeDegree v := by
  let w := (G.usedVertices.get v)
  have pos : 0<G.wholeDegree w := mem_used.mp (List.getElem_mem ..)
  have parity := G.degree_parity (fun _ => true) w
  simp only [Bool.true_and,parity_count,nsum_bool] at parity
  have bound : G.size (G.endParity w) ≤ G.wholeDegree w := by
    unfold size wholeDegree degree; rw [← nsum_bool]
    apply nsum_mono; intro e _
    unfold endParity cut
    by_cases a : G.tail e=w <;> by_cases b : G.head e=w <;> simp [a,b]
  have ne := br (fun x => decide (x=w))
  change G.size (G.endParity w) ≠ 1 at ne
  change G.wholeDegree w%2=G.size (G.endParity w)%2 at parity
  change 2 ≤ G.withoutIsolates.degree _ v
  exact (G.used_degree (fun _ => true) v).symm ▸ (show 2≤G.wholeDegree w by omega)

def keepUsedCover {G : Graph} (C : G.Cover) : G.withoutIsolates.Cover :=
  ⟨C.red,C.green,C.blue,(G.used_even _).mpr C.red_even,(G.used_even _).mpr C.green_even,
    (G.used_even _).mpr C.blue_even,C.covers⟩

def restoreIsolates (G : Graph) (C : G.withoutIsolates.Cover) : G.Cover :=
  ⟨C.red,C.green,C.blue,(G.used_even _).mp C.red_even,(G.used_even _).mp C.green_even,
    (G.used_even _).mp C.blue_even,C.covers⟩

theorem restore_shortest (G : Graph) (C : G.withoutIsolates.Cover) (short : IsShortest C) :
    IsShortest (G.restoreIsolates C) := fun A => short (keepUsedCover A)

end ShortestCycleCover.Graph
