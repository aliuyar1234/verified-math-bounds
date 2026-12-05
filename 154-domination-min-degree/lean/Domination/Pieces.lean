import Domination.Cycles
import Domination.Reduction

namespace Domination

inductive Piece (n : Nat) where
  | isolate (x : Fin n)
  | edge (u v : Fin n)
  | cycle (C : Cycle n)

def Piece.nodes : Piece n → List (Fin n)
  | .isolate x => [x]
  | .edge x y => [x,y]
  | .cycle C => C.nodes

def Piece.Valid (G : SimpleGraph n) (D : List (Fin n)) : Piece n → Prop
  | .isolate x => x ∈ white G D ∧ whiteDegree G (white G D) x = 0
  | .edge x y => x ∈ white G D ∧ y ∈ white G D ∧ G.adj x y = true ∧
      whiteDegree G (white G D) x = 1 ∧ whiteDegree G (white G D) y = 1
  | .cycle C => C.nodes ⊆ white G D ∧ C.Follows G ∧ ∀ x ∈ C.nodes, whiteDegree G (white G D) x = 2

theorem Piece.nodes_nonempty (p : Piece n) : p.nodes ≠ [] := by
  cases p with
  | isolate x => simp [nodes]
  | edge x y => simp [nodes]
  | cycle C =>
    have h := C.large
    exact List.length_pos_iff.mp (by change 0<C.nodes.length; rw [C.length_nodes]; omega)

theorem Piece.nodes_nodup (p : Piece n) (h : p.Valid G D) : p.nodes.Nodup := by
  cases p with
  | isolate x => simp [nodes]
  | edge x y =>
    have ne : x≠y := by
      intro he
      have ha := h.2.2.1
      rw [he,G.loopless] at ha
      contradiction
    simp [nodes,ne]
  | cycle C => exact C.nodup

theorem Piece.closed (p : Piece n) (h : p.Valid G D) : ClosedWhite G D p.nodes := by
  cases p with
  | isolate x =>
    obtain ⟨hx,h0⟩ := h
    refine ⟨by simpa [nodes] using hx,?_⟩
    intro u hu y hy ha
    have e : u=x := by simpa [nodes] using hu
    subst u
    have hh := mem_positive_degree G (white G D) x y hy ha
    omega
  | edge x y =>
    obtain ⟨hx,hy,hxy,kx,ky⟩ := h
    refine ⟨by simpa [nodes] using And.intro hx hy,?_⟩
    intro u hu z hz huz
    have e : u=x ∨ u=y := by simpa [nodes] using hu
    obtain rfl | rfl := e
    · have he := one_only _ (Nat.le_of_eq kx) (List.mem_filter.mpr ⟨hy,hxy⟩) (List.mem_filter.mpr ⟨hz,huz⟩)
      simp [nodes,he]
    · have he := one_only _ (Nat.le_of_eq ky) (List.mem_filter.mpr ⟨hx,(G.symm _ _).trans hxy⟩)
        (List.mem_filter.mpr ⟨hz,huz⟩)
      simp [nodes,he]
  | cycle C => exact C.closed_of_degree _ _ h.2.1 h.1 (fun u hu => Nat.le_of_eq (h.2.2 u hu))

structure Pieces (G : SimpleGraph n) (D : List (Fin n)) where
  parts : List (Piece n)
  valid : ∀ p ∈ parts, p.Valid G D
  disjoint : (parts.flatMap Piece.nodes).Nodup
  exhaustive : ∀ x, x ∈ parts.flatMap Piece.nodes ↔ x ∈ white G D

theorem pieces_of_no_move (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (hD : D.Nodup)
    (hmin : ∀ x, r.params.d ≤ degree G x) (none : ∀ A, ¬ GoodMove r.params G D A) :
    Nonempty (Pieces G D) := by
  let W := white G D
  obtain ⟨hw,hb⟩ := degree_reduction r G D hD hmin none
  have follow (x y : Fin n) (hx : x ∈ W) (hy : y ∈ W) (hx2 : whiteDegree G W x = 2)
      (hxy : G.adj x y = true) : whiteDegree G W y=2 := by
    have hp := mem_positive_degree G W y x hx ((G.symm y x).trans hxy)
    have hmax := hw y hy
    change whiteDegree G W y ≤ 2 at hmax
    by_cases h1 : whiteDegree G W y=1
    · exact False.elim (none [x] (path_good r G D hD hmin hw hb x y hx hx2 (List.mem_filter.mpr ⟨hy,hxy⟩) h1))
    · omega
  have extract (R : List (Fin n)) (hne : R ≠ []) (cl : ClosedWhite G D R) :
      ∃ p : Piece n, p.Valid G D ∧ p.nodes ⊆ R := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil R hne
    have hxW := cl.1 hx
    by_cases h0 : whiteDegree G W x=0
    · exact ⟨.isolate x,⟨hxW,h0⟩,by simpa [Piece.nodes] using hx⟩
    by_cases h1 : whiteDegree G W x=1
    · obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (show 0<whiteDegree G W x by omega))
      obtain ⟨hyW,hxy⟩ := List.mem_filter.mp hy
      have hyR := cl.2 x hx y hyW hxy
      have hp := mem_positive_degree G W y x hxW ((G.symm y x).trans hxy)
      have hd : whiteDegree G W y ≤ 2 := hw y hyW
      have hy1 : whiteDegree G W y=1 := by
        by_cases he : whiteDegree G W y=2
        · have hh := follow y x hyW hxW he ((G.symm y x).trans hxy)
          omega
        · omega
      exact ⟨.edge x y,⟨hxW,hyW,hxy,h1,hy1⟩,by simpa [Piece.nodes] using And.intro hx hyR⟩
    · let S := R.filter (fun y => decide (whiteDegree G W y=2))
      have hx2 : whiteDegree G W x=2 := by have : whiteDegree G W x ≤ 2 := hw x hxW; omega
      have hxs : x ∈ S := List.mem_filter.mpr ⟨hx,by simp [hx2]⟩
      have sne : S ≠ [] := fun he => by rw [he] at hxs; contradiction
      have kd (u) (hu : u ∈ S) : whiteDegree G W u=2 := of_decide_eq_true (List.mem_filter.mp hu).2
      have sub : S ⊆ R := List.filter_sublist.subset
      obtain ⟨C,hC,ec⟩ := find_cycle G S W sne (white_nodup G D) (by
        intro u hu v hv huv
        exact List.mem_filter.mpr ⟨cl.2 u (sub hu) v hv huv,
          decide_eq_true (follow u v (cl.1 (sub hu)) hv (kd u hu) huv)⟩) kd
      exact ⟨.cycle C,⟨fun _ h => cl.1 (sub (hC h)),ec,fun u hu => kd u (hC hu)⟩,fun _ h => sub (hC h)⟩
  suffices split : ∀ R : List (Fin n), ClosedWhite G D R →
      ∃ ps : List (Piece n), (∀ p ∈ ps, p.Valid G D) ∧ (ps.flatMap Piece.nodes).Nodup ∧
        ∀ x, x ∈ ps.flatMap Piece.nodes ↔ x ∈ R by
    obtain ⟨ps,hp,hn,hs⟩ := split W ⟨fun _ h => h,fun _ _ _ h _ => h⟩
    exact ⟨⟨ps,hp,hn,hs⟩⟩
  intro R cl
  induction ord : R.length using Nat.strongRecOn generalizing R with
  | ind z ih =>
    by_cases empty : R=[]
    · subst R
      exact ⟨[],by simp,by simp,by simp⟩
    obtain ⟨p,hp,sub⟩ := extract R empty cl
    let tail := R.filter (fun x => decide (x ∉ p.nodes))
    have memTail (x) : x ∈ tail ↔ x ∈ R ∧ x ∉ p.nodes := by simp [tail]
    have small : tail.length < z := by
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ p.nodes_nonempty
      have hm : x ∈ R.filter (fun x => decide (x ∈ p.nodes)) := List.mem_filter.mpr ⟨sub hx,by simp [hx]⟩
      have pos : 0 < (R.filter (fun x => decide (x ∈ p.nodes))).length := List.length_pos_iff.mpr (fun he => by rw [he] at hm; contradiction)
      have ht := complementary_length R (fun x => decide (x ∈ p.nodes))
      change 0 < (R.filter (fun x => decide (x ∈ p.nodes))).length at pos
      have eq : R.filter (fun x => !decide (x ∈ p.nodes)) = tail := by
        unfold tail
        apply List.filter_congr
        intro u _
        by_cases h : u ∈ p.nodes <;> simp [h]
      rw [eq] at ht
      omega
    have tc : ClosedWhite G D tail := by
      refine ⟨fun x hx => cl.1 ((memTail x).mp hx).1,?_⟩
      intro x hx y hy hxy
      obtain ⟨hxR,hxp⟩ := (memTail x).mp hx
      exact (memTail y).mpr ⟨cl.2 x hxR y hy hxy,fun hyp =>
        hxp ((p.closed hp).2 y hyp x (cl.1 hxR) ((G.symm y x).trans hxy))⟩
    obtain ⟨ps,hps,hn,hs⟩ := ih tail.length small tail tc rfl
    refine ⟨p::ps,?_,?_,?_⟩
    · simpa only [List.forall_mem_cons] using And.intro hp hps
    · apply List.nodup_append.mpr
      refine ⟨p.nodes_nodup hp,hn,?_⟩
      intro x hx y hy he
      exact ((memTail y).mp ((hs y).mp hy)).2 (he ▸ hx)
    · intro x
      simp only [List.flatMap_cons,List.mem_append,hs,memTail]
      by_cases hx : x ∈ p.nodes <;> simp [hx]
      exact sub hx

end Domination
