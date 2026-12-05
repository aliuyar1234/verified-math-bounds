import ShortestCycleCover.SplitChoice
import ShortestCycleCover.CircuitWalk

namespace ShortestCycleCover.Graph

/-- Smooth one incidence at a degree-two vertex. The erased edge may itself
    be a loop. The old vertex ID stays available and becomes isolated. -/
structure Smoothing (G : Graph) where
  low : G.Vertex
  far : G.Vertex
  edge : G.Edge
  ends : G.Across edge low far
  degree : G.wholeDegree low=2

namespace Smoothing

variable {G : Graph} (a : Smoothing G)

def merge (v : G.Vertex) := if v=a.low then a.far else v
def keep := G.edges.filter (fun i => decide (i≠a.edge))

abbrev graph : Graph where
  n := G.n
  m := a.keep.length
  tail i := a.merge (G.tail (a.keep.get i))
  head i := a.merge (G.head (a.keep.get i))

theorem mem_keep (i : G.Edge) : i ∈ a.keep ↔ i≠a.edge := by simp [keep,edges]

def index (i : G.Edge) (h : i≠a.edge) : a.graph.Edge :=
  ⟨a.keep.idxOf i,List.idxOf_lt_length_of_mem ((a.mem_keep i).mpr h)⟩

theorem get_index (i : G.Edge) (h : i≠a.edge) : a.keep.get (a.index i h)=i := List.getElem_idxOf _

theorem get_ne (i : a.graph.Edge) : a.keep.get i≠a.edge := (a.mem_keep _).mp (List.getElem_mem ..)

theorem index_get (i : a.graph.Edge) : a.index (a.keep.get i) (a.get_ne i)=i := by
  apply Fin.ext; exact (List.filter_sublist.nodup (List.nodup_finRange _)).idxOf_getElem _ _

theorem partition (f : G.Edge → Nat) : nsum G.edges f=nsum a.graph.edges (fun i => f (a.keep.get i))+f a.edge := by
  change _=nsum (List.finRange a.keep.length) _+_
  have indexed : nsum (List.finRange a.keep.length) (fun i => f (a.keep.get i))=nsum a.keep f := nsum_indices a.keep f
  rw [indexed]
  have pick := nsum_pick G.edges (List.nodup_finRange _) a.edge f
  simp only [List.mem_finRange,↓reduceIte] at pick
  change _=nsum (G.edges.filter _) f+_
  rw [sum_filter,← pick,← nsum_add]
  apply nsum_congr; intro i _; by_cases eq : i=a.edge <;> simp [eq,Ne.symm]

theorem counts : a.graph.m+1=G.m := by
  have h := a.partition (fun _ => 1)
  simpa only [nsum_const,edges,List.length_finRange,Nat.one_mul] using h.symm

theorem incidences_edge (v : G.Vertex) : G.incidences v a.edge=(decide (a.low=v)).toNat+(decide (a.far=v)).toNat := by
  rcases a.ends with ⟨h,k⟩|⟨h,k⟩ <;> simp [incidences,h,k,Nat.add_comm]

/-- Number of surviving half-edges at the removed vertex, before merging. -/
theorem remaining : nsum a.graph.edges (fun i => G.incidences a.low (a.keep.get i))=
    if a.low=a.far then 0 else 1 := by
  have h := a.partition (G.incidences a.low)
  have old : nsum G.edges (G.incidences a.low)=2 := a.degree
  rw [old,a.incidences_edge] at h
  by_cases eq : a.low=a.far <;> simp [eq,Ne.symm] at h ⊢ <;> omega

theorem single_unit {n : Nat} (f : Fin n → Nat) (one : nsum (List.finRange n) f=1) :
    ∃ j, ∀ i, f i=if j=i then 1 else 0 := by
  have some : ∃ j, f j≠0 := by
    by_cases h : ∃ j, f j≠0
    · exact h
    · have z := nsum_zero (List.finRange n) f (fun i _ => Classical.byContradiction (fun u => h ⟨i,u⟩)); omega
  obtain ⟨j,hj⟩ := some
  refine ⟨j,fun i => ?_⟩
  have lim := nsum_member (List.mem_finRange j) f
  by_cases eq : j=i
  · subst i; simp; omega
  · have two := two_points eq f
    have le : nsum (List.finRange n) (fun u => if u=j ∨ u=i then f u else 0)≤nsum (List.finRange n) f := by
      apply nsum_mono; intro u _; split <;> omega
    rw [two] at le; simp [eq]; omega

/-- A nonloop has exactly one surviving mate at the low vertex. -/
theorem mate (nonloop : a.low≠a.far) : ∃ j : a.graph.Edge, ∀ i,
    G.incidences a.low (a.keep.get i)=if j=i then 1 else 0 := by
  apply single_unit
  simpa [nonloop] using a.remaining

theorem bridgeless (br : G.Bridgeless) : a.graph.Bridgeless := by
  intro S
  let U := fun v => S (a.merge v)
  have erased : G.cut U a.edge=false := by
    rcases a.ends with ⟨h,k⟩|⟨h,k⟩ <;> simp [cut,U,merge,h,k]
  have h := a.partition (fun i => (G.cut U i).toNat)
  have eq : G.size (G.cut U)=a.graph.size (a.graph.cut S) := by
    unfold size; simp only [← nsum_bool]
    rw [erased,Bool.toNat_false,Nat.add_zero] at h
    exact h
  rw [← eq]; exact br U

end Smoothing
end ShortestCycleCover.Graph
