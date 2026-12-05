import ShortestCycleCover.PrunedDiscounts

namespace ShortestCycleCover.Graph

theorem at_most_one (ls : List α) (pick : α → Bool) (apart : ls.Pairwise (fun a b => pick a=true → pick b=false)) :
    nsum ls (fun x => (pick x).toNat)≤1 := by
  induction ls with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp apart
    cases h : pick a with
    | false => simpa [h] using ih tail
    | true =>
      have zero := nsum_zero xs (fun x => (pick x).toNat) (fun x hx => by rw [head x hx h]; rfl)
      simp [h,zero]

theorem disjoint_load {m : Nat} (gs : List α) (nodes : α → List (Fin m))
    (apart : gs.Pairwise (fun a b => ∀ v ∈ nodes a,v ∉ nodes b)) (take : α → Bool) (v : Fin m) :
    nsum gs (fun g => (take g && decide (v ∈ nodes g)).toNat)≤1 := by
  apply at_most_one; apply apart.imp
  intro a b disjoint on
  have ha := (Bool.and_eq_true _ _).mp on
  have off := disjoint v (of_decide_eq_true ha.2)
  simp [off]

theorem hit_groups {m : Nat} (gs : List α) (nodes : α → List (Fin m))
    (apart : gs.Pairwise (fun a b => ∀ v ∈ nodes a,v ∉ nodes b)) (flag : Fin m → Bool) (take : α → Bool)
    (witness : ∀ g ∈ gs, take g=true → ∃ v ∈ nodes g,flag v=true) :
    (gs.filter take).length≤((List.finRange m).filter flag).length := by
  rw [← nsum_bool,← nsum_bool]
  have low := nsum_mono (xs:=gs) (f:=fun g => (take g).toNat)
    (g:=fun g => nsum (List.finRange m) (fun v => (take g && decide (v ∈ nodes g) && flag v).toNat)) (by
      intro g hg; cases sel : take g with
      | false => exact Nat.zero_le _
      | true =>
        obtain ⟨v,hv,yes⟩ := witness g hg sel
        have h := nsum_member (List.mem_finRange v) (fun x => (take g && decide (x ∈ nodes g) && flag x).toNat)
        simpa [sel,hv,yes] using h)
  rw [nsum_swap] at low
  apply Nat.le_trans low; apply nsum_mono; intro v _
  cases fv : flag v with
  | false => simp [nsum_const]
  | true => simpa using disjoint_load gs nodes apart take v

theorem singleton_savings {m : Nat} (gs : List α) (nodes : α → List (Fin m))
    (apart : gs.Pairwise (fun a b => ∀ v ∈ nodes a,v ∉ nodes b)) (take : α → Bool)
    (cost cap : Fin m → Nat) (bounded : ∀ i,cost i≤cap i)
    (bonus : ∀ g ∈ gs,take g=true → ∃ i,nodes g=[i] ∧ cost i+1≤cap i) :
    nsum (List.finRange m) cost+(gs.filter take).length≤nsum (List.finRange m) cap := by
  let flag := fun i => decide (cost i<cap i)
  have size := hit_groups gs nodes apart flag take (by
    intro g hg sel; obtain ⟨i,hi,strict⟩ := bonus g hg sel; exact ⟨i,by simp [hi],decide_eq_true (by omega)⟩)
  have each (i : Fin m) : cost i+(flag i).toNat≤cap i := by
    have := bounded i; by_cases h : cost i<cap i <;> simp [flag,h] <;> omega
  have all := nsum_mono (xs:=List.finRange m) (fun i _ => each i)
  rw [nsum_add,nsum_bool] at all; omega

theorem lost_credits {H : Graph} {F : H.Mask} {z : FactorQuotient H F} {q : H.Flow}
    (gs : List (OriginalDiscount z q)) (apart : gs.Pairwise (fun a b => ∀ v ∈ a.vertices,v ∉ b.vertices))
    (T : H.Mask) (sel : Fin z.n → Bool) (empty : ∀ g ∈ gs,∀ v ∈ g.vertices,sel v=false) :
    nsum (gs.filter (fun g => !z.graph.untouchedGroup T g.vertices)) OriginalDiscount.value≤
      2*(z.graph.vertices.filter (fun v => z.graph.touched T v && !sel v)).length := by
  let lost := fun g : OriginalDiscount z q => !z.graph.untouchedGroup T g.vertices
  have count := hit_groups gs OriginalDiscount.vertices apart (fun v => z.graph.touched T v && !sel v) lost (by
    intro g hg h
    obtain ⟨v,hv,hit⟩ := (show ∃ v ∈ g.vertices,z.graph.touched T v=true by simpa [lost,untouchedGroup,List.all_eq_false] using h)
    exact ⟨v,hv,by simp [hit,empty g hg v hv]⟩)
  have bound := nsum_mono (xs:=gs.filter lost) (g:=fun _ => 2) (fun g _ => g.small)
  rw [nsum_const] at bound
  exact Nat.le_trans bound (Nat.mul_le_mul_left 2 count)

theorem forest_charges {Q : Graph} (R : Q.Mask) (forest : Q.Forest R) (active : Q.Vertex → Bool)
    (ends : ∀ e,R e=true → active (Q.tail e)=true ∧ active (Q.head e)=true)
    (gs : List α) (nodes : α → List Q.Vertex) (take : α → Bool)
    (apart : gs.Pairwise (fun a b => ∀ v ∈ nodes a,v ∉ nodes b))
    (slot : ∀ g ∈ gs, take g=true → (∃ v,v ∈ nodes g) ∧ (∀ v ∈ nodes g,active v=true) ∧ Q.closedGroup R (nodeSet (Q:=Q) (nodes g))) :
    Q.size R+(gs.filter take).length≤(Q.vertices.filter active).length := by
  let tags := (gs.filter take).map (fun g => nodeSet (Q:=Q) (nodes g))
  have ok (x : Q.Vertex → Bool) (hx : x ∈ tags) :
      (∃ v,x v=true) ∧ (∀ v,x v=true → active v=true) ∧ Q.closedGroup R x := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    obtain ⟨ing,selected⟩ := List.mem_filter.mp hg
    obtain ⟨⟨v,mem⟩,inside,closed⟩ := slot g ing selected
    exact ⟨⟨v,decide_eq_true mem⟩,fun v h => inside v (of_decide_eq_true h),closed⟩
  have sep : tags.Pairwise (fun a b => ∀ v,a v=true → b v=false) := by
    apply List.pairwise_map.mpr; apply (apart.sublist List.filter_sublist).imp
    intro a b h v hv; exact decide_eq_false (h v (of_decide_eq_true hv))
  simpa only [tags,List.length_map] using forest_slots R forest active ends tags ok sep

theorem forest_charges_bonus {Q : Graph} (R : Q.Mask) (forest : Q.Forest R) (active : Q.Vertex → Bool)
    (ends : ∀ e,R e=true → active (Q.tail e)=true ∧ active (Q.head e)=true)
    (gs : List α) (nodes : α → List Q.Vertex) (take : α → Bool)
    (apart : gs.Pairwise (fun a b => ∀ v ∈ nodes a,v ∉ nodes b))
    (slot : ∀ g ∈ gs, take g=true → (∃ v,v ∈ nodes g) ∧ (∀ v ∈ nodes g,active v=true) ∧ Q.closedGroup R (nodeSet (Q:=Q) (nodes g)))
    (bonus : Bool) (unused : bonus=true → ∃ v,active v=true ∧ ∀ g ∈ gs,v ∉ nodes g) :
    Q.size R+(gs.filter take).length+bonus.toNat≤(Q.vertices.filter active).length := by
  cases bonus with
  | false => simpa using forest_charges R forest active ends gs nodes take apart slot
  | true =>
    let tags := (gs.filter take).map (fun g => nodeSet (Q:=Q) (nodes g))
    let leftover := fun v => active v && !tags.any (fun tag => tag v)
    have ok (x : Q.Vertex → Bool) (hx : x ∈ tags) :
        (∃ v,x v=true) ∧ (∀ v,x v=true → active v=true) ∧ Q.closedGroup R x := by
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
      obtain ⟨ing,selected⟩ := List.mem_filter.mp hg
      obtain ⟨⟨v,mem⟩,inside,closed⟩ := slot g ing selected
      exact ⟨⟨v,decide_eq_true mem⟩,fun v h => inside v (of_decide_eq_true h),closed⟩
    have sep : tags.Pairwise (fun a b => ∀ v,a v=true → b v=false) := by
      apply List.pairwise_map.mpr; apply (apart.sublist List.filter_sublist).imp
      intro a b h v hv; exact decide_eq_false (h v (of_decide_eq_true hv))
    have closed : Q.closedGroup R leftover := by
      intro e he
      have agree (a : Q.Vertex → Bool) (ha : a ∈ tags) : a (Q.tail e)=a (Q.head e) := by
        have h := (ok a ha).2.2 e he; change (a (Q.tail e) ^^ a (Q.head e))=false at h
        cases u : a (Q.tail e) <;> cases v : a (Q.head e) <;> simp_all
      have eq : tags.any (fun a => a (Q.tail e))=tags.any (fun a => a (Q.head e)) := by
        apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true,List.any_eq_true]
        exact ⟨fun ⟨a,ha,u⟩ => ⟨a,ha,(agree a ha).symm.trans u⟩,fun ⟨a,ha,u⟩ => ⟨a,ha,(agree a ha).trans u⟩⟩
      simp [cut,leftover,(ends e he).1,(ends e he).2,eq]
    obtain ⟨v,av,free⟩ := unused rfl
    have has : leftover v=true := by
      have none : tags.any (fun a => a v)=false := List.any_eq_false.mpr (by
        intro a ha; obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha; simp [nodeSet,free g (List.mem_filter.mp hg).1])
      simp [leftover,av,none]
    have newSlots := forest_slots R forest active ends (leftover::tags) (by
      intro a ha; rcases List.mem_cons.mp ha with rfl|h
      · exact ⟨⟨v,has⟩,fun _ hv => ((Bool.and_eq_true _ _).mp hv).1,closed⟩
      · exact ok a h) (.cons (by
        intro a ha u on
        have none := ((Bool.and_eq_true _ _).mp on).2
        cases h : a u with
        | false => rfl
        | true => have yes : tags.any (fun a => a u)=true := List.any_eq_true.mpr ⟨a,ha,h⟩; simp [yes] at none) sep)
    simp only [tags,List.length_cons,List.length_map] at newSlots; simp; omega

end ShortestCycleCover.Graph
