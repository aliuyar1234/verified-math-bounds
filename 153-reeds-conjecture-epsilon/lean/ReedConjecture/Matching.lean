import ReedConjecture.Hall
namespace Reed.Matching
open Reed.Hall Classical
noncomputable section
attribute [local instance] propDecidable

abbrev Pairs := List (Nat × Nat)
def endpoints (ps : Pairs) := ps.flatMap fun p => [p.1,p.2]
def vertices (ps : Pairs) (ss : List Nat) := endpoints ps ++ ss

theorem mem_vertices {v : Nat} {ps : Pairs} {ss : List Nat} :
    v ∈ vertices ps ss ↔ (∃ p ∈ ps, v = p.1 ∨ v = p.2) ∨ v ∈ ss := by
  simp [vertices,endpoints]

theorem length_vertices (ps : Pairs) (ss : List Nat) :
    (vertices ps ss).length = 2*ps.length+ss.length := by
  simp only [vertices,List.length_append]
  suffices (endpoints ps).length = 2*ps.length by omega
  induction ps with
  | nil => rfl
  | cons p ps ih => change (endpoints ps).length+1+1 = 2*(ps.length+1); omega

def permitted (ps : Pairs) (x y : Nat) :=
  x = y ∨ (x,y) ∈ ps ∨ (y,x) ∈ ps

def listSize (cs : List Nat) (R : Nat → Nat → Prop) (p : Nat → Prop) (x : Nat) :=
  card cs (fun c => p c ∧ R x c)

structure Sizes (ps : Pairs) (ss cs : List Nat) (R : Nat → Nat → Prop) (p : Nat → Prop) : Prop where
  paired : ∀ t ∈ ps, ps.length ≤ listSize cs R p t.1 ∧ ps.length ≤ listSize cs R p t.2 ∧
    2*ps.length+ss.length ≤ listSize cs R p t.1 + listSize cs R p t.2
  single : ∀ v ∈ ss, ps.length+ss.length ≤ listSize cs R p v

def Colourable (ps : Pairs) (ss cs : List Nat) (R : Nat → Nat → Prop) (p : Nat → Prop) :=
  ∃ f : Nat → Nat, (∀ v ∈ vertices ps ss, f v ∈ cs ∧ p (f v) ∧ R v (f v)) ∧
    ∀ x ∈ vertices ps ss, ∀ y ∈ vertices ps ss, f x = f y → permitted ps x y

theorem card_append (xs ys : List Nat) (s : Nat → Prop) :
    card (xs++ys) s = card xs s + card ys s := by simp [card]

theorem card_le_length (xs : List Nat) (s : Nat → Prop) : card xs s ≤ xs.length :=
  List.countP_le_length

theorem count_partial (ps : Pairs) (s : Nat → Prop)
    (h : ∀ q ∈ ps, ¬(s q.1 ∧ s q.2)) : card (endpoints ps) s ≤ ps.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons q ps ih =>
    have H := ih (fun t ht => h t (.tail _ ht))
    have no := h q (.head _)
    change card (q.1::q.2::endpoints ps) s ≤ ps.length+1
    rw [card_cons,card_cons]
    by_cases ha : s q.1 <;> by_cases hb : s q.2 <;> simp_all <;> omega

theorem restrict_size (cs : List Nat) (cd : cs.Nodup) (R : Nat → Nat → Prop)
    (p : Nat → Prop) (c v : Nat) :
    listSize cs R p v ≤ listSize cs R (fun y => p y ∧ y ≠ c) v + 1 := by
  let A := fun y => p y ∧ R v y
  have H := card_difference cs A (· = c)
  have one := card_mono (u := cs) (s := fun y => A y ∧ y=c) (t := (· = c)) (fun _ _ h => h.2)
  rw [card_single cd] at one
  have rest : card cs (fun y => A y ∧ ¬y=c) = listSize cs R (fun y => p y ∧ y ≠ c) v := by
    apply card_congr
    intro y _
    dsimp [A]
    grind
  change card cs A ≤ _
  rw [← H,rest]
  split at one <;> omega

theorem disjointHall (ps : Pairs) (ss cs : List Nat) (R : Nat → Nat → Prop)
    (p : Nat → Prop) (sizes : Sizes ps ss cs R p)
    (disj : ∀ q ∈ ps, ∀ c ∈ cs, p c → R q.1 c → ¬R q.2 c) :
    HallCondition (vertices ps ss) cs R (fun _ => True) p := by
  intro t _
  let vs := vertices ps ss
  let N := fun c => p c ∧ neighbors vs R t c
  have inc (x : Nat) (hx : x ∈ vs) (tx : t x) : listSize cs R p x ≤ card cs N :=
    card_mono (fun c _ h => ⟨h.1,x,hx,tx,h.2⟩)
  by_cases pair : ∃ q ∈ ps, t q.1 ∧ t q.2
  · obtain ⟨q,hq,ta,tb⟩ := pair
    let A := fun c => p c ∧ R q.1 c
    let B := fun c => p c ∧ R q.2 c
    have hu := card_union cs A B
    have d : card cs (fun c => B c ∧ ¬A c) = card cs B := by
      apply card_congr
      intro c hc
      exact ⟨And.left,fun bc => ⟨bc,fun ac => disj q hq c hc ac.1 ac.2 bc.2⟩⟩
    rw [d] at hu
    have a : q.1 ∈ vs := mem_vertices.mpr (.inl ⟨q,hq,.inl rfl⟩)
    have b : q.2 ∈ vs := mem_vertices.mpr (.inl ⟨q,hq,.inr rfl⟩)
    have le : card cs (fun c => A c ∨ B c) ≤ card cs N :=
      card_mono (fun c _ h => h.elim
        (fun h => ⟨h.1,q.1,a,ta,h.2⟩) (fun h => ⟨h.1,q.2,b,tb,h.2⟩))
    rw [hu] at le
    exact Nat.le_trans (card_le_length vs t) (by
      rw [length_vertices]; exact Nat.le_trans (sizes.paired q hq).2.2 le)
  · have partialCount := count_partial ps t (fun q hq ht => pair ⟨q,hq,ht⟩)
    have splitCount := card_append (endpoints ps) ss t
    change card (endpoints ps ++ ss) t ≤ card cs N
    rw [splitCount]
    by_cases single : ∃ x ∈ ss, t x
    · obtain ⟨x,hx,tx⟩ := single
      have := Nat.le_trans (sizes.single x hx) (inc x (mem_vertices.mpr (.inr hx)) tx)
      have := card_le_length ss t
      omega
    · have hzero := (card_zero (u := ss) (s := t)).mpr (fun x hx tx => single ⟨x,hx,tx⟩)
      rw [hzero,Nat.add_zero]
      by_cases existsEnd : ∃ q ∈ ps, t q.1 ∨ t q.2
      · obtain ⟨q,hq,h⟩ := existsEnd
        rcases h with ha | hb
        · exact Nat.le_trans partialCount (Nat.le_trans (sizes.paired q hq).1 (inc _ (mem_vertices.mpr (.inl ⟨q,hq,.inl rfl⟩)) ha))
        · exact Nat.le_trans partialCount (Nat.le_trans (sizes.paired q hq).2.1 (inc _ (mem_vertices.mpr (.inl ⟨q,hq,.inr rfl⟩)) hb))
      · apply Nat.le_trans (Nat.le_of_eq (card_zero.mpr ?_)) (Nat.zero_le _)
        intro x hx tx
        obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp hx
        simp at h
        rcases h with rfl | rfl
        · exact existsEnd ⟨q,hq,.inl tx⟩
        · exact existsEnd ⟨q,hq,.inr tx⟩

theorem listColouring (ps : Pairs) (ss cs : List Nat) (R : Nat → Nat → Prop) (p : Nat → Prop)
    (vd : (vertices ps ss).Nodup) (cd : cs.Nodup) (sizes : Sizes ps ss cs R p) :
    Colourable ps ss cs R p := by
  classical
  by_cases common : ∃ q ∈ ps, ∃ c ∈ cs, p c ∧ R q.1 c ∧ R q.2 c
  · obtain ⟨q,hq,c,hc,pc,ra,rb⟩ := common
    let rest := ps.erase q
    let newP := fun y => p y ∧ y ≠ c
    have len : rest.length+1=ps.length := by
      have := List.length_pos_of_mem hq
      simp only [rest,List.length_erase_of_mem hq]
      omega
    have perm : (vertices ps ss).Perm (q.1::q.2::vertices rest ss) := by
      have eq := ((List.perm_cons_erase hq).map (fun t : Nat × Nat => [t.1,t.2])).flatten.append_right ss
      simpa only [vertices,endpoints, List.flatMap_def,List.map_cons,List.flatten_cons,List.cons_append,List.nil_append, List.append_assoc] using eq
    obtain ⟨aNot,ht⟩ := List.nodup_cons.mp (perm.nodup_iff.mp vd)
    obtain ⟨bNot,smaller⟩ := List.nodup_cons.mp ht
    have aNot' : q.1 ∉ vertices rest ss := fun h => aNot (.tail _ h)
    have newSizes : Sizes rest ss cs R newP := by
      constructor
      · intro t ht
        obtain ⟨ha,hb,hboth⟩ := sizes.paired t (List.mem_of_mem_erase ht)
        have A := restrict_size cs cd R p c t.1
        have B := restrict_size cs cd R p c t.2
        change rest.length ≤ listSize cs R (fun y => p y ∧ y ≠ c) t.1 ∧ _
        dsimp only [newP]
        omega
      · intro x hx
        have hx' := sizes.single x hx
        have A := restrict_size cs cd R p c x
        dsimp only [newP]
        omega
    obtain ⟨f,hf,proper⟩ := listColouring rest ss cs R newP smaller cd newSizes
    let old := fun x => x = q.1 ∨ x = q.2
    have belongs {x} (hx : x ∈ vertices ps ss) (h : ¬old x) : x ∈ vertices rest ss := by
      have hm := perm.mem_iff.mp hx
      simp only [List.mem_cons] at hm
      exact hm.elim (fun h' => False.elim (h (.inl h'))) (fun h' => h'.elim (fun k => False.elim (h (.inr k))) id)
    refine ⟨fun x => if old x then c else f x, ?_, ?_⟩
    · intro x hx
      by_cases h : old x
      · simp only [h,ite_true]
        exact ⟨hc,pc,h.elim (fun e => e ▸ ra) (fun e => e ▸ rb)⟩
      · simp only [h,ite_false]
        have := hf x (belongs hx h)
        exact ⟨this.1,this.2.1.1,this.2.2⟩
    · intro x hx y hy he
      by_cases ox : old x <;> by_cases oy : old y <;> simp [ox,oy] at he
      · rcases ox with hx | hx <;> rcases oy with hy | hy <;> simp_all [permitted]
      · exact False.elim ((hf y (belongs hy oy)).2.1.2 he.symm)
      · exact False.elim ((hf x (belongs hx ox)).2.1.2 he)
      · rcases proper x (belongs hx ox) y (belongs hy oy) he with h | h | h
        · exact .inl h
        · exact .inr (.inl (List.mem_of_mem_erase h))
        · exact .inr (.inr (List.mem_of_mem_erase h))
  · have disj := fun q hq c hc pc ra rb => common ⟨q,hq,c,hc,pc,ra,rb⟩
    obtain ⟨f,hf,inj⟩ := marriage _ _ vd cd R _ _ (disjointHall ps ss cs R p sizes disj)
    exact ⟨f,fun x hx => hf x hx trivial,fun x hx y hy eq => .inl (inj x hx y hy trivial trivial eq)⟩
termination_by ps.length
decreasing_by dsimp only [rest] at len; omega
end
end Reed.Matching
