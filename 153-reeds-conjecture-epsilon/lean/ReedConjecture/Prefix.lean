import ReedConjecture.Pairing
namespace Reed.Pairing
variable {V : Type} [DecidableEq V] {adj : V → V → Bool}

theorem Trace.edges {xs u hs ps} (t : Trace adj xs u hs ps) :
    ∀ q ∈ ps, q.1 ∈ xs ∧ q.2 ∈ xs ∧ adj q.2 q.1 = true := by
  induction t with
  | start => simp
  | newPart v t _ ih =>
    intro q hq
    obtain ⟨a,b,c⟩ := ih q hq
    exact ⟨.tail _ a,.tail _ b,c⟩
  | pair v a t ha edge ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨.tail _ (t.subset a ha),.head _,edge⟩
    · obtain ⟨h,b,c⟩ := ih q hq
      exact ⟨.tail _ h,.tail _ b,c⟩

/-- The output is a genuine partition of the input occurrences. -/
theorem Trace.partition {xs u hs ps} (t : Trace adj xs u hs ps) :
    xs.Perm (u ++ ps.flatMap (fun q => [q.1,q.2])) := by
  induction t with
  | start => exact .nil
  | newPart v t _ ih => exact ih.cons v
  | @pair vs u heads pairs v a t ha _ ih =>
    let tail := pairs.flatMap (fun q => [q.1,q.2])
    have before : vs.Perm (a :: (u.erase a ++ tail)) :=
      ih.trans ((List.perm_cons_erase ha).append_right tail)
    have move : (u.erase a ++ a :: v :: tail).Perm (a :: v :: (u.erase a ++ tail)) :=
      List.perm_middle.trans (List.Perm.cons _ List.perm_middle)
    exact (before.cons v).trans ((List.Perm.swap ..).trans move.symm)

def touched (prior : List V) (p : Parts V) :=
  p.singles.countP (fun v => decide (v ∈ prior)) +
    p.pairs.countP (fun (v,w) => decide (v ∈ prior ∨ w ∈ prior))

private theorem touched_later (prior later : List V) (disj : ∀ v ∈ later, v ∉ prior) :
    touched prior (greedy adj (later++prior)) = touched prior (greedy adj prior) := by
  induction later with
  | nil => rfl
  | cons v later ih =>
    have hv := disj v (.head _)
    rw [← ih (fun w hw => disj w (.tail _ hw))]
    simp only [List.cons_append,greedy]
    split
    next h => simp [touched,hv]
    next a h =>
      have mem := List.mem_of_find?_eq_some h
      have count := (List.perm_cons_erase mem).countP_eq (fun v => decide (v ∈ prior))
      simp only [touched,List.countP_cons]
      by_cases ha : a ∈ prior <;> simp [hv,ha] at count ⊢ <;> omega

/-- Count parts in the *final* matching touching the chronological prefix prior. -/
theorem prefixFinal {W : Nat} (bound : IndependenceBound adj W) (prior later : List V)
    (hd : (later++prior).Nodup) : 2*touched prior (greedy adj (later++prior)) ≤ prior.length+W := by
  obtain ⟨_,nd,disj⟩ := List.pairwise_append.mp hd
  rw [touched_later prior later (fun v hv hp => disj v hv v hp rfl)]
  let p := greedy adj prior
  have t := greedy_trace adj prior
  have sing : p.singles.countP (fun v => decide (v ∈ prior)) = p.singles.length := by
    exact List.countP_eq_length.mpr (fun x hx => by simpa using t.subset x hx)
  have both : p.pairs.countP (fun (v,w) => decide (v ∈ prior ∨ w ∈ prior)) = p.pairs.length := by
    apply List.countP_eq_length.mpr
    intro q hq
    simp [ (t.edges q hq).1 ]
  change 2*(p.singles.countP _ + p.pairs.countP _) ≤ _
  rw [sing,both,← t.counts.2]
  exact prefixCount bound t nd
end Reed.Pairing
