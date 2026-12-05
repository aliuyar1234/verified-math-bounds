import CrossingVariants.GraphCounts
import CrossingVariants.Replay
namespace CrossingVariants
namespace PeelTrace

def order {R : Nat → Nat → Bool} {xs tail : List Nat} : PeelTrace r R xs tail → List Nat
  | .stop ys _ => ys
  | .remove e _ _ _ _ t => e::t.order

theorem order_perm {R : Nat → Nat → Bool} {xs tail : List Nat} (t : PeelTrace r R xs tail) : t.order.Perm xs := by
  induction t with
  | stop => exact .refl _
  | remove e p _ _ _ _ ih => exact (ih.cons e).trans p.symm

def witnesses {R : Nat → Nat → Bool} {xs tail : List Nat} (ends : Nat → Mask n) : PeelTrace r R xs tail → List (Mask n)
  | .stop _ _ => []
  | .remove e _ marks _ _ t => unionFrom (ends e) (marks.map ends)::t.witnesses ends

theorem length_partition {R : Nat → Nat → Bool} {xs tail : List Nat} (ends : Nat → Mask n) (t : PeelTrace r R xs tail) :
    (t.witnesses ends).length+tail.length = xs.length := by
  induction t with
  | stop => simp [witnesses]
  | remove e p _ _ _ _ ih => have := p.length_eq; simp [witnesses] at *; omega

theorem witness_size {R : Nat → Nat → Bool} {xs tail : List Nat} (ends : Nat → Mask n) (t : PeelTrace r R xs tail)
    (arity : ∀ i ∈ xs, size n (ends i) = 2) :
    ∀ w ∈ t.witnesses ends, size n w ≤ 2+2*r := by
  induction t with
  | stop => simp [witnesses]
  | @remove ys rest tail e p marks chosen markslen t ih =>
    have ae := arity e (p.mem_iff.mpr (by simp))
    have ar (i) (hi : i ∈ rest) := arity i (p.mem_iff.mpr (by simp [hi]))
    intro w hw; simp only [witnesses,List.mem_cons] at hw
    rcases hw with rfl|hw
    · have h := union_size (marks.map ends) (ends e) (by
        intro z hz; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
        exact ar i (List.mem_filter.mp (chosen.subset hi)).1)
      simp [markslen,ae] at h; exact h
    · exact ih ar w hw

def after {R : Nat → Nat → Bool} {xs tail : List Nat} (ends : Nat → Mask n) (s : Mask n) : PeelTrace r R xs tail → List Nat
  | .stop ys _ => activeEdges ends s ys
  | .remove e _ marks _ _ t =>
    if survives n (ends e) s && !survives n (unionFrom (ends e) (marks.map ends)) s
    then e::t.after ends s else t.after ends s

theorem after_sublist {R : Nat → Nat → Bool} {xs tail : List Nat} (ends : Nat → Mask n) (s : Mask n) (t : PeelTrace r R xs tail) :
    (t.after ends s).Sublist (activeEdges ends s t.order) := by
  induction t with
  | stop => exact .refl _
  | remove e p marks ch cnt t ih =>
    cases h : survives n (ends e) s <;> cases v : survives n (unionFrom (ends e) (marks.map ends)) s <;>
      simp only [after,order,activeEdges,List.filter_cons,h,v,Bool.false_and,Bool.true_and,Bool.not_false,
        Bool.not_true,ite_true,Bool.false_eq_true,ite_false] <;> first | exact ih | exact .cons _ ih | exact .cons_cons _ ih

theorem counts {R : Nat → Nat → Bool} {xs tail : List Nat} (ends : Nat → Mask n) (s : Mask n) (t : PeelTrace r R xs tail) :
    let full := activeEdges ends s t.order
    let rem := t.after ends s
    let hits := observed (t.witnesses ends) s
    (full.length : Q) = rem.length+hits ∧ numberX R rem+(r : Q)*hits ≤ numberX R full := by
  induction t with
  | stop => simp [order,after,witnesses,observed,total]; grind
  | @remove ys rest tail e p marks ch cnt t ih =>
    let full := activeEdges ends s t.order
    let rem := t.after ends s
    let hits := observed (t.witnesses ends) s
    change (full.length : Q) = (rem.length : Q)+hits ∧ numberX R rem+(r : Q)*hits ≤ numberX R full at ih
    obtain ⟨length',cost⟩ := ih
    let mark := unionFrom (ends e) (marks.map ends)
    have part : observed ((mark)::t.witnesses ends) s = oneIf (survives n mark s)+hits := rfl
    have grow : activeEdges ends s (e::t.order) = if survives n (ends e) s then e::full else full := by
      simp only [activeEdges,full,List.filter_cons]
    dsimp only [order,witnesses,after]; rw [part,grow]
    change ((if survives n (ends e) s then e::full else full).length : Q) =
      ((if survives n (ends e) s && !survives n mark s then e::rem else rem).length : Q)+(oneIf (survives n mark s)+hits) ∧
      numberX R (if survives n (ends e) s && !survives n mark s then e::rem else rem)+
        (r : Q)*(oneIf (survives n mark s)+hits) ≤ numberX R (if survives n (ends e) s then e::full else full)
    by_cases survived : survives n mark s = true
    · have h := survived
      rw [show mark = unionFrom (ends e) (marks.map ends) by rfl,union_survives,Bool.and_eq_true] at h
      obtain ⟨center,partners⟩ := h
      have allAlive : marks.filter (fun i => survives n (ends i) s) = marks := List.filter_eq_self.mpr (by
        intro i hi; exact List.all_eq_true.mp partners (ends i) (List.mem_map.mpr ⟨i,hi,rfl⟩))
      have lower := (ch.filter (fun i => survives n (ends i) s)).length_le
      rw [allAlive,cnt] at lower
      have eq : ((rest.filter (R e)).filter (fun i => survives n (ends i) s)).length = full.countP (R e) := by
        have hp := ((t.order_perm.filter (fun i => survives n (ends i) s)).filter (R e)).length_eq
        dsimp only [full,activeEdges]; rw [List.countP_eq_length_filter,hp]; simp [List.filter_filter,Bool.and_comm]
      rw [eq] at lower
      have lowerQ : (r : Q) ≤ full.countP (R e) := by exact_mod_cast lower
      simp only [center,survived,Bool.not_true,Bool.true_and,Bool.false_eq_true,ite_true,ite_false,
        List.length_cons,numberX_cons,oneIf]; grind only
    · have notEvent : survives n mark s = false := Bool.eq_false_iff.mpr survived
      have smaller : ((rem.countP (R e) : Nat) : Q) ≤ full.countP (R e) :=
        Rat.natCast_le_natCast.mpr (t.after_sublist ends s).countP_le
      cases center : survives n (ends e) s <;>
        simp [notEvent,numberX_cons,oneIf] <;> grind only
end PeelTrace
end CrossingVariants
