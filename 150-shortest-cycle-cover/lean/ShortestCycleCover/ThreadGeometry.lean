import ShortestCycleCover.ThreadFlows

namespace ShortestCycleCover.Graph

/-- At every internal thread vertex exactly the two neighboring edges cross
    the singleton cut. Equal endpoint IDs are permitted for a thread circuit. -/
inductive AlongThread (G : Graph) : G.Edge → G.Edge → Prop where
  | refl (a : G.Edge) : AlongThread G a a
  | adjacent (a b : G.Edge) (v : G.Vertex)
      (incidence : ∀ i, G.endParity v i=(decide (a=i) ^^ decide (b=i))) : AlongThread G a b
  | trans {a b c} : AlongThread G a b → AlongThread G b c → AlongThread G a c

theorem alongThread_bit {G : Graph} (f : G.Mask) (hf : G.Even f) {a b}
    (path : G.AlongThread a b) : f a=f b := by
  induction path with
  | refl => rfl
  | trans _ _ left right => exact left.trans right
  | adjacent a b v h =>
    by_cases same : a=b
    · rw [same]
    · have only (i : G.Edge) : (f i && G.endParity v i).toNat =
          (if a=i then (f i).toNat else 0)+(if b=i then (f i).toNat else 0) := by
        rw [h]; by_cases ia : a=i <;> by_cases ib : b=i <;> simp_all
      have p := parity_count G.edges (fun e => f e && G.endParity v e)
      rw [hf v] at p
      simp only [only,nsum_add,nsum_pick _ (List.nodup_finRange _) a,
        nsum_pick _ (List.nodup_finRange _) b,List.mem_finRange,↓reduceIte] at p
      cases ha : f a <;> cases hb : f b <;> simp_all

theorem alongThread_label {G : Graph} (q : G.Flow) {a b} (path : G.AlongThread a b) :
    label q a=label q b := Prod.ext (alongThread_bit q.fst q.fst_even path) (alongThread_bit q.snd q.snd_even path)

/-- Geometric obligations for contracting prefixes of the ordered threads.
    None of these fields bounds a zero count or a cover length. -/
structure ThreadGeometry (G : Graph) (C : G.Mask) where
  j : Nat
  initialSegment : Nat → G.Mask
  start : G.size (initialSegment 0)=0
  inside : ∀ i e, initialSegment i e=true → C e=true
  monotone : ∀ i, i<j-3 → G.size (initialSegment i) ≤ G.size (initialSegment (i+1))
  circuit : ∀ i, i ≤ j-3 → (G.collapse (initialSegment i)).Circuit (surviving C (initialSegment i))
  sortedThreads : ∀ i, i<j-3 →
    (G.collapse (initialSegment i)).LongThreads (surviving C (initialSegment i))
      (G.size (initialSegment (i+1))-G.size (initialSegment i))
  terminal : let P := initialSegment (j-3)
    ∃ a b c : G.Edge, ∀ e, surviving C P e=true →
      (G.collapse P).AlongThread e a ∨ (G.collapse P).AlongThread e b ∨ (G.collapse P).AlongThread e c

theorem local_thread_saving (sz : SongZhuThreads) {G : Graph} {C : G.Mask}
    (ec : G.Even C) (plan : ThreadGeometry G C) (q : G.Flow) :
    ∃ t : G.Flow, sameOutside C q t ∧
      4*zeros C t*LogSaving.K plan.j+G.size C ≤ G.size C*LogSaving.K plan.j := by
  obtain ⟨t,minimal⟩ := minimum_zeros C q
  let S := fun i => G.size (plan.initialSegment i)
  let Δ := G.size C-4*zeros C t
  have range := (admissible_range ec minimal minimal.1).2
  have alt (i : Nat) (hi : i<plan.j-3) : G.size C ≤ 4*S i+Δ ∨ S (i+1) ≤ 2*S i+Δ := by
    have := contraction_alternative sz C _ (plan.inside i) ec (plan.circuit i (by omega)) _
      (plan.sortedThreads i hi) q t minimal
    have := plan.monotone i hi
    dsimp [S,Δ]; omega
  let P := plan.initialSegment (plan.j-3)
  let startFlow := projectFlow P q
  obtain ⟨a,b,c,repr⟩ := plan.terminal
  have colors (e : G.Edge) (he : surviving C P e=true) : label startFlow e=label startFlow a ∨
      label startFlow e=label startFlow b ∨ label startFlow e=label startFlow c := by
    rcases repr e he with ha|hb|hc
    · exact Or.inl (alongThread_label startFlow ha)
    · exact Or.inr (Or.inl (alongThread_label startFlow hb))
    · exact Or.inr (Or.inr (alongThread_label startFlow hc))
  have circ := plan.circuit (plan.j-3) (Nat.le_refl _)
  obtain ⟨x,xe,xz⟩ := terminal_missing (G:=G.collapse P) _ (circuit_even circ) startFlow _ _ _ colors
  obtain ⟨lift,lext,_,bound⟩ := restore C P (plan.inside _) q x xe
  change zeros (G:=G.collapse P) (surviving C P) x=0 at xz
  rw [xz,Nat.zero_add] at bound
  have low := minimal.2 lift lext
  have last : G.size C ≤ 4*S (plan.j-3)+Δ := by
    change G.size C ≤ 4*G.size P+(G.size C-4*zeros C t)
    omega
  have gain := LogSaving.local_gain S (G.size C) Δ plan.j plan.start alt last
  have eq : Δ+4*zeros C t=G.size C := by dsimp [Δ]; omega
  have hp := congrArg (fun x => x*LogSaving.K plan.j) eq
  refine ⟨t,minimal.1,?_⟩; grind

end ShortestCycleCover.Graph
