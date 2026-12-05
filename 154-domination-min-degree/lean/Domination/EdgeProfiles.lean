import Domination.Marks

namespace Domination

def keptAt (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (x b : Fin n) :=
  decide (b ∈ retained r G D x)

def markedHits (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (x : Fin n) :=
  ((retained r G D x).filter (fun b => decide (b ∈ markedBlues r G D))).length

def edgeProfile (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (u v : Fin n) :=
  Counting.profileOf (markedRows r G D) (keptAt r G D u) (keptAt r G D v)

def edgeRepair (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (u v : Fin n) (σ : List (Fin n)) :=
  !(σ.any (keptAt r G D u)) || !(σ.any (keptAt r G D v))

private theorem sum_row_counts (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (p : Fin n → Bool) :
    sumOver (markedRows r G D) (fun row => row.countP p) = (markedBlues r G D).countP p := by
  unfold markedRows markedBlues
  rw [sumOver_map]
  generalize isolates G D = I
  induction I with
  | nil => rfl
  | cons a as ih => simp [ih]

namespace Terminal
variable {r : Row} {G : SimpleGraph n} {D : List (Fin n)}

theorem represented_choices (s : Terminal r G D) (u : Fin n) :
    sumOver (markedRows r G D) (fun row => row.countP (keptAt r G D u)) = markedHits r G D u := by
  rw [sum_row_counts,List.countP_eq_length_filter]
  let M := markedBlues r G D
  let R := retained r G D u
  have nr : R.Nodup := (List.take_sublist _ _).nodup (blueNeighbors_nodup G D u)
  have he (b) : b ∈ M.filter (keptAt r G D u) ↔ b ∈ R.filter (fun x => decide (x ∈ M)) := by
    simp [keptAt,M,R,and_comm]
  exact Nat.le_antisymm ((List.filter_sublist.nodup s.marked_nodup).length_le_of_subset (fun x hx => (he x).mp hx))
    ((List.filter_sublist.nodup nr).length_le_of_subset (fun x hx => (he x).mpr hx))

theorem edge_columns (s : Terminal r G D) (u v : Fin n) :
    Profiles.total (edgeProfile r G D u v) Prod.fst = markedHits r G D u ∧
    Profiles.total (edgeProfile r G D u v) Prod.snd = markedHits r G D v := by
  constructor
  · simpa only [Profiles.total,edgeProfile,Counting.profileOf,List.map_map,Function.comp_def,sumOver] using s.represented_choices u
  · simpa only [Profiles.total,edgeProfile,Counting.profileOf,List.map_map,Function.comp_def,sumOver] using s.represented_choices v

theorem marked_disjoint_edge (s : Terminal r G D) {u v : Fin n} (edge : (Piece.edge u v).Valid G D)
    {row : List (Fin n)} (hr : row ∈ markedRows r G D) {b : Fin n} (hb : b ∈ row) :
    (keptAt r G D u b && keptAt r G D v b)=false := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hxW,k0⟩ := (mem_isolates G D x).mp hx
  obtain ⟨huW,hvW,huv,ku,kv⟩ := edge
  have hxu : x≠u := by intro he; subst u; omega
  have huv' : u≠v := by intro he; subst v; simp [G.loopless] at huv
  by_cases hitU : b ∈ retained r G D u
  · by_cases hitV : b ∈ retained r G D v
    · have hbridge := s.bridge_white hxW huW k0 hxu ((mem_bridges G D x u b).mpr
          ⟨(mark_neighbor hb).1,(mark_neighbor hb).2,(retained_neighbor hitU).2⟩)
      obtain he | he := hbridge.2 v (List.mem_filter.mpr ⟨hvW,(retained_neighbor hitV).2⟩)
      · subst v; omega
      · exact False.elim (huv' he.symm)
    · simp [keptAt,hitV]
  · simp [keptAt,hitU]

private theorem column_bound (s : Terminal r G D) (u) (hu : u ∈ white G D) (ku : whiteDegree G (white G D) u=1)
    (row) (hr : row ∈ markedRows r G D) : row.countP (keptAt r G D u) < Profiles.limit r.params.d := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hxW,kx⟩ := (mem_isolates G D x).mp hx
  rw [List.countP_eq_length_filter]
  apply Nat.lt_of_le_of_lt _ (s.parallel_bound hxW hu kx ku)
  apply (List.filter_sublist.nodup ((List.take_sublist _ _).nodup (blueNeighbors_nodup G D x))).length_le_of_subset
  intro b hb
  obtain ⟨hm,hk⟩ := List.mem_filter.mp hb
  have hr : b ∈ retained r G D u := of_decide_eq_true hk
  exact (mem_bridges G D x u b).mpr ⟨(mark_neighbor hm).1,(mark_neighbor hm).2,(retained_neighbor hr).2⟩

theorem edge_admissible (s : Terminal r G D) {u v : Fin n} (edge : (Piece.edge u v).Valid G D) :
    Profiles.Admissible r.params.d (Profiles.active (edgeProfile r G D u v)) := by
  have hu := edge.1
  have hv := edge.2.1
  have ku := edge.2.2.2.1
  have kv := edge.2.2.2.2
  obtain ⟨left,right⟩ := s.edge_columns u v
  refine ⟨?_,?_,?_⟩
  · intro q hq
    obtain ⟨hm,hPos⟩ := List.mem_filter.mp hq
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hm
    have hl := s.column_bound u hu ku row hr
    have hr' := s.column_bound v hv kv row hr
    have hn := s.rows_length row hr
    let p := keptAt r G D u
    let q := keptAt r G D v
    have bound := indicator_union row p q
    have zero : row.filter (fun b => p b && q b) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      rw [show (p b && q b)=false from s.marked_disjoint_edge edge hr hb]
      decide
    rw [zero] at bound
    have size := (List.filter_sublist (p := fun b => p b || q b) (l := row)).length_le
    simp only [← List.countP_eq_length_filter,List.length_nil,Nat.add_zero] at bound
    have pos : (row.countP p,row.countP q) ≠ (0,0) := by simpa [p,q] using hPos
    have positive : 0 < row.countP p+row.countP q := by
      by_cases a : row.countP p=0
      · by_cases b : row.countP q=0
        · exact False.elim (pos (Prod.ext a b))
        · omega
      · omega
    refine ⟨hl,hr',positive,?_⟩
    change row.countP p+row.countP q ≤ _
    rw [← bound,List.countP_eq_length_filter]
    omega
  · rw [Profiles.active_total _ _ rfl,left,← s.retained_length ku]
    exact List.filter_sublist.length_le
  · rw [Profiles.active_total _ _ rfl,right,← s.retained_length kv]
    exact List.filter_sublist.length_le

theorem edge_count_cost (s : Terminal r G D) {u v : Fin n} (h : (Piece.edge u v).Valid G D) :
    let k := markedHits r G D u + markedHits r G D v
    let outcomes := Counting.outcomes (markedRows r G D)
    3*r.params.T*outcomes.countP (edgeRepair r G D u v) ≤
      (6*r.params.w+3*k*(r.params.b 2-r.params.b 1)+(2*(r.params.d-1)-k)*r.params.b 3)*outcomes.length := by
  have result := Counting.edge_expected_cost r (markedRows r G D) (keptAt r G D u) (keptAt r G D v)
    s.rows_length (fun _ hr _ hb => s.marked_disjoint_edge h hr hb) (s.edge_admissible h)
  change 3*r.params.T*(Counting.outcomes (markedRows r G D)).countP (edgeRepair r G D u v) ≤
    (6*r.params.w + 3*Profiles.size (edgeProfile r G D u v)*(r.params.b 2-r.params.b 1) +
    (2*(r.params.d-1)-Profiles.size (edgeProfile r G D u v))*r.params.b 3)*_ at result
  simpa only [Profiles.size,(s.edge_columns u v).1,(s.edge_columns u v).2] using result

end Terminal
end Domination
