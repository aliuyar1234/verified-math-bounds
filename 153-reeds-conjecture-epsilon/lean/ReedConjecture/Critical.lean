import ReedConjecture.Matching
import ReedConjecture.Stopping
namespace Reed.Critical
open Reed.Hall Reed.Matching Classical
noncomputable section
attribute [local instance] propDecidable

structure Graph where
  adj : Nat → Nat → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loopless : ∀ x, ¬adj x x

def degree (Q : Graph) (vs : List Nat) (v : Nat) := card vs (Q.adj v)
def edges (Q : Graph) : List Nat → Nat
  | [] => 0
  | x::xs => degree Q xs x + edges Q xs

theorem degree_perm (Q : Graph) {xs ys : List Nat} (perm : xs.Perm ys) (v : Nat) :
    degree Q xs v = degree Q ys v := perm.countP_eq _

theorem edges_perm (Q : Graph) {xs ys : List Nat} (perm : xs.Perm ys) :
    edges Q xs = edges Q ys := by
  induction perm with
  | nil => rfl
  | cons x h ih => simp only [edges,degree_perm Q h,ih]
  | swap x y xs =>
    simp only [edges,degree,card_cons]
    by_cases h : Q.adj x y
    · simp [h,Q.symm h]; omega
    · simp [h,show ¬Q.adj y x from fun k => h (Q.symm k)]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem delete_one (Q : Graph) {vs rem : List Nat} {v : Nat} (perm : vs.Perm (v::rem)) :
    edges Q vs = degree Q vs v + edges Q rem := by
  rw [edges_perm Q perm,degree_perm Q perm]
  simp [edges,degree,card_cons,Q.loopless]

theorem delete_two (Q : Graph) {vs rem : List Nat} {a b : Nat} (perm : vs.Perm (a::b::rem)) :
    degree Q vs a + degree Q vs b + edges Q rem ≤ edges Q vs + 1 := by
  rw [edges_perm Q perm,degree_perm Q perm,degree_perm Q perm]
  simp only [edges,degree,card_cons]
  by_cases hab : Q.adj a b <;> by_cases hba : Q.adj b a <;> simp [Q.loopless,hab,hba] <;> omega

/-- Precisely the uncolourable residual-list property (1), restricted to subsets of U. -/
def Residual (Q : Graph) (U : List Nat) (E : Nat) :=
  ∀ vs : List Nat, vs.Nodup → vs ≠ [] → (∀ x ∈ vs, x ∈ U) →
    ∃ (cs : List Nat) (R : Nat → Nat → Prop), cs.Nodup ∧
      (∀ x ∈ vs, vs.length ≤ E + degree Q vs x + listSize cs R (fun _ => True) x) ∧
      ¬∃ f : Nat → Nat, (∀ x ∈ vs, f x ∈ cs ∧ R x (f x)) ∧
        ∀ x ∈ vs, ∀ y ∈ vs, f x = f y → x = y ∨ Q.adj x y

structure Layout (Q : Graph) (U : List Nat) where
  ps : Pairs
  ss : List Nat
  nd : (vertices ps ss).Nodup
  inside : ∀ v ∈ vertices ps ss, v ∈ U
  matched : ∀ q ∈ ps, Q.adj q.1 q.2

def Layout.vs {Q U} (s : Layout Q U) := vertices s.ps s.ss

theorem pair_first (ps : Pairs) (ss : List Nat) {q} (hq : q ∈ ps) :
    (vertices ps ss).Perm (q.1::q.2::vertices (ps.erase q) ss) := by
  have eq := ((List.perm_cons_erase hq).map (fun t : Nat × Nat => [t.1,t.2])).flatten.append_right ss
  simpa only [vertices,endpoints,List.flatMap_def,List.map_cons,List.flatten_cons,List.cons_append,List.nil_append,List.append_assoc] using eq

theorem match_bound (Q : Graph) (U : List Nat) (E : Nat) (lists : Residual Q U E)
    (s : Layout Q U) : Stopping.target s.vs.length s.ps.length E ≤ edges Q s.vs := by
  apply Stopping.induction (S := Layout Q U) (fun s => s.vs.length) (fun s => s.ps.length) (fun s => edges Q s.vs) E _ s
  intro s hm hh
  have nonempty : s.vs ≠ [] := by intro h; rw [h] at hh; simp at hh
  obtain ⟨cs,R,cd,lower,bad⟩ := lists s.vs s.nd nonempty s.inside
  let L := listSize cs R (fun _ => True)
  have noSizes : ¬Sizes s.ps s.ss cs R (fun _ => True) := by
    intro hs
    obtain ⟨f,valid,proper⟩ := listColouring _ _ _ _ _ s.nd cd hs
    apply bad
    refine ⟨f,fun x hx => ⟨(valid x hx).1,(valid x hx).2.2⟩,?_⟩
    intro x hx y hy eq
    rcases proper x hx y hy eq with e | e | e
    · exact .inl e
    · exact .inr (s.matched (x,y) e)
    · exact .inr (Q.symm (s.matched (y,x) e))
  have lengthEq : s.vs.length = 2*s.ps.length+s.ss.length := length_vertices ..
  by_cases un : ∃ v ∈ s.ss, L v < s.ps.length+s.ss.length
  · obtain ⟨v,hv,small⟩ := un
    have perm : s.vs.Perm (v :: vertices s.ps (s.ss.erase v)) :=
      ((List.perm_cons_erase hv).append_left (endpoints s.ps)).trans List.perm_middle
    let t : Layout Q U := ⟨s.ps,s.ss.erase v,(List.nodup_cons.mp (perm.nodup_iff.mp s.nd)).2,
      fun x hx => s.inside x (perm.mem_iff.mpr (.tail _ hx)),s.matched⟩
    have ord := perm.length_eq
    have deg := lower v (perm.mem_iff.mpr (.head _))
    change _ ≤ E+degree Q s.vs v+L v at deg
    refine ⟨.singleton,t,?_,rfl,?_⟩
    · change (vertices s.ps (s.ss.erase v)).length = s.vs.length-1
      simp only [List.length_cons] at ord; omega
    · change edges Q (vertices s.ps (s.ss.erase v)) + (s.ps.length-E) ≤ edges Q s.vs
      have := delete_one Q perm; omega
  · have failure : ∃ q ∈ s.ps, L q.1 < s.ps.length ∨ L q.2 < s.ps.length ∨
          L q.1+L q.2 < s.vs.length := by
      apply Classical.byContradiction
      intro neg
      apply noSizes
      constructor
      · intro q hq
        have h : ¬(L q.1 < s.ps.length ∨ L q.2 < s.ps.length ∨ L q.1+L q.2 < s.vs.length) :=
          fun k => neg ⟨q,hq,k⟩
        change _ ≤ L q.1 ∧ _ ≤ L q.2 ∧ _ ≤ L q.1+L q.2
        omega
      · intro v hv
        exact Nat.le_of_not_gt (fun h => un ⟨v,hv,h⟩)
    obtain ⟨q,hq,hfail⟩ := failure
    let rem := s.ps.erase q
    let tail := vertices rem s.ss
    have perm : s.vs.Perm (q.1::q.2::tail) := pair_first _ _ hq
    have ordered := perm.length_eq
    simp only [List.length_cons] at ordered
    have v₁ : q.1 ∈ s.vs := perm.mem_iff.mpr (.head _)
    have v₂ : q.2 ∈ s.vs := perm.mem_iff.mpr (.tail _ (.head _))
    have deg₁ := lower q.1 v₁
    have deg₂ := lower q.2 v₂
    change _ ≤ E+degree Q s.vs q.1+L q.1 at deg₁
    change _ ≤ E+degree Q s.vs q.2+L q.2 at deg₂
    have mlen : rem.length = s.ps.length-1 := List.length_erase_of_mem hq
    have mat : ∀ t ∈ rem, Q.adj t.1 t.2 := fun t ht => s.matched t (List.mem_of_mem_erase ht)
    have one (a b : Nat) (ab : s.vs.Perm (a::b::tail)) (short : L a < s.ps.length) :
        ∃ (r : Stopping.Removal) (t : Layout Q U),
          t.vs.length = Stopping.orderAfter s.vs.length r ∧ t.ps.length = Stopping.matchesAfter s.ps.length r ∧
          edges Q t.vs + Stopping.charge s.vs.length s.ps.length E r ≤ edges Q s.vs := by
      have perm' : s.vs.Perm (a::vertices rem (b::s.ss)) :=
        ab.trans (List.Perm.cons _ List.perm_middle.symm)
      let t : Layout Q U := ⟨rem,b::s.ss,(List.nodup_cons.mp (perm'.nodup_iff.mp s.nd)).2,
        fun x hx => s.inside x (perm'.mem_iff.mpr (.tail _ hx)),mat⟩
      have ord := perm'.length_eq
      simp only [List.length_cons] at ord
      have deg := lower a (perm'.mem_iff.mpr (.head _))
      change _ ≤ E+degree Q s.vs a+L a at deg
      refine ⟨.matched,t,?_,mlen,?_⟩
      · change (vertices rem (b::s.ss)).length = s.vs.length-1; omega
      · change edges Q (vertices rem (b::s.ss))+(s.vs.length-s.ps.length-E) ≤ edges Q s.vs
        have := delete_one Q perm'; omega
    rcases hfail with h | h | h
    · exact one _ _ perm h
    · exact one _ _ (perm.trans (List.Perm.swap ..)) h
    · let t : Layout Q U := ⟨rem,s.ss,(List.nodup_cons.mp (List.nodup_cons.mp (perm.nodup_iff.mp s.nd)).2).2,
        fun x hx => s.inside x (perm.mem_iff.mpr (.tail _ (.tail _ hx))),mat⟩
      refine ⟨.pair,t,?_,mlen,?_⟩
      · change tail.length = s.vs.length-2; omega
      · change edges Q tail+(s.vs.length-2*E-1) ≤ edges Q s.vs
        have := delete_two Q perm
        omega
end
end Reed.Critical
