import FractionalChromatic.Demands
import FractionalChromatic.PathCounts

namespace FractionalChromatic
open TwoHop

def walks (G : SimpleGraph n) (v : Fin n) : List (Fin n × Fin n) :=
  ((List.finRange n).filter (G.adj v)).flatMap fun y =>
    (((List.finRange n).filter (fun z => G.adj y z && decide (z ≠ v))).map fun z => (y,z))

theorem mem_walks {G : SimpleGraph n} {v y z : Fin n} :
    (y,z) ∈ walks G v ↔ G.adj v y = true ∧ G.adj y z = true ∧ z ≠ v := by
  simp [walks, and_assoc]; grind

private theorem sumL_flatMap (l : List α) (F : α → List β) (g : β → Rat) :
    sumL (l.flatMap F) g = sumL l (fun i => sumL (F i) g) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.flatMap_cons, sumL_cons, ← ih]
    unfold sumL; rw [List.map_append, List.sum_append]

private theorem sumL_map (l : List α) (f : α → β) (g : β → Rat) :
    sumL (l.map f) g = sumL l (fun i => g (f i)) := by simp [sumL, List.map_map, Function.comp_def]

theorem pathSum_walks (G : SimpleGraph n) (ht : TriangleFree G) (v : Fin n)
    (F : Fin n → Fin n → Rat) :
    pathSum G v F = sumL (walks G v) (fun p => F p.1 p.2) := by
  unfold walks; rw [sumL_flatMap, sumL_filter]
  simp only [sumL_map, sumL_filter]
  unfold pathSum vsum
  have move (t : Bool) (f : Fin n → Rat) :
      (if t then sumL (List.finRange n) f else 0) =
        sumL (List.finRange n) (fun j => if t then f j else 0) := by
    cases t <;> simp [sumL_const]
  have move' (t : Bool) (f : Fin n → Rat) :
      (if t then 0 else sumL (List.finRange n) f) =
        sumL (List.finRange n) (fun j => if t then 0 else f j) := by
    cases t <;> simp [sumL_const]
  simp only [move', move]
  rw [sumL_swap]
  apply sumL_congr; intro y _
  apply sumL_congr; intro z _
  by_cases e : z = v
  · subst z; simp [closed]
  · have ne := beq_eq_false_iff_ne.mpr (Ne.symm e)
    have edge : G.adj z y = G.adj y z := G.symm z y
    cases vy : G.adj v y <;> cases yz : G.adj y z <;> cases vz : G.adj v z <;>
      simp [closed, e, ne, edge, yz, vz] <;> grind [TriangleFree, G.symm]

theorem walks_count (G : SimpleGraph n) (d : Nat) (reg : ∀ i, degree G i = d) (v : Fin n) :
    (walks G v).length = d*(d-1) := by
  let L := (List.finRange n).filter (G.adj v)
  have size (y : Fin n) (hy : y ∈ L) :
      ((List.finRange n).filter (fun z => G.adj y z && decide (z ≠ v))).length = d-1 := by
    have vy := (List.mem_filter.mp hy).2
    have yv := (G.symm y v).trans vy
    let ns := (List.finRange n).filter (G.adj y)
    have mem : v ∈ ns := List.mem_filter.mpr ⟨List.mem_finRange _,yv⟩
    have eqL : (List.finRange n).filter (fun z => G.adj y z && decide (z ≠ v)) =
        ns.filter (fun z => z != v) := by
      unfold ns; rw [List.filter_filter]
      congr 1; funext z
      by_cases h : z = v <;> simp [h, bne, beq_eq_false_iff_ne]
    rw [eqL, ← List.Nodup.erase_eq_filter (List.Pairwise.filter _ (List.nodup_finRange n)), List.length_erase_of_mem mem]
    rw [← reg y]; simp [ns, degree, List.countP_eq_length_filter]
  have aux (l : List (Fin n)) (sub : l ⊆ L) :
      (l.flatMap (fun y => (((List.finRange n).filter
        (fun z => G.adj y z && decide (z ≠ v))).map fun z => (y,z)))).length = l.length*(d-1) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have h := size i (sub (by simp))
      have shorter :=  ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
      simp only [List.flatMap_cons, List.length_append, List.length_map, h, shorter, List.length_cons,
        Nat.add_mul, Nat.one_mul]; omega
  have hL : L.length = d := by simpa [L, degree, List.countP_eq_length_filter] using reg v
  have final := aux L (fun _ hx => hx)
  rw [hL] at final
  exact final

end FractionalChromatic
