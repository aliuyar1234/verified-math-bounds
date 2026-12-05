import CrossingLemma.Sampling
namespace CrossingLemma

def ReplayLayout.leftEdges {D : SimpleDrawingModel n} (R : ReplayLayout D) (s : Mask n) :=
  ((R.marks.filter fun g => !survives n g.event s).map MarkedEdge.center) ++ R.otherEdges

def ReplayLayout.possiblePoints {D : SimpleDrawingModel n} (R : ReplayLayout D) (s : Mask n) :=
  ((R.marks.filter fun g => !survives n g.event s).flatMap MarkedEdge.points) ++ R.otherCrossings

theorem replay_accounting {D : SimpleDrawingModel n} (R : ReplayLayout D) (s : Mask n) :
    observed D.edges s = eventCount R s+observed (R.leftEdges s) s ∧
    observed D.crossings s = 6*eventCount R s+observed (R.possiblePoints s) s := by
  let kept := fun g : MarkedEdge n => !survives n g.event s
  have aux (gs : List (MarkedEdge n)) :
      observed (gs.map MarkedEdge.center) s =
        observed (gs.map MarkedEdge.event) s+observed ((gs.filter kept).map MarkedEdge.center) s ∧
      observed (gs.flatMap MarkedEdge.points) s =
        6*observed (gs.map MarkedEdge.event) s+observed ((gs.filter kept).flatMap MarkedEdge.points) s := by
    induction gs with
    | nil => simp [observed,total]; grind
    | cons g gs ih =>
      have obs (e : Mask n) (l : List (Mask n)) : observed (e::l) s = oneIf (survives n e s)+observed l s := rfl
      obtain ⟨he,hx⟩ := ih
      cases hg : survives n g.event s with
      | false =>
        have k : kept g = true := by simp [kept,hg]
        simp only [List.map_cons,List.flatMap_cons,obs,observed_append,List.filter_cons,k,ite_true,hg,
          show oneIf false = 0 by rfl]; grind
      | true =>
        have k : kept g = false := by simp [kept,hg]
        obtain ⟨e,x⟩ := marked_survival g s hg
        simp only [List.map_cons,List.flatMap_cons,obs,observed_append,List.filter_cons,k,Bool.false_eq_true,
          ite_false,hg,e,x,show oneIf true = 1 by rfl]; grind
  have ⟨e,x⟩ := aux R.marks
  unfold ReplayLayout.leftEdges ReplayLayout.possiblePoints eventCount
  rw [observed_perm R.edgeOrder,observed_perm R.crossingOrder]
  simp only [observed_append]; dsimp only [kept] at e x; grind

theorem observed_sublist {xs ys : List (Mask n)} (h : xs.Sublist ys) (s : Mask n) :
    observed xs s ≤ observed ys s := by
  induction h with
  | slnil => exact Rat.le_refl
  | cons a _ ih =>
    change _ ≤ oneIf (survives n a s)+observed _ s
    have nonneg : 0 ≤ oneIf (survives n a s) := by unfold oneIf; split <;> decide +kernel
    grind
  | cons_cons a _ ih => change oneIf (survives n a s)+observed _ s ≤ oneIf (survives n a s)+observed _ s; grind

/-- Greedy deletion in an arbitrary finite conflict graph. -/
inductive PeelTrace (R : α → α → Bool) : List α → List α → Type where
  | stop (xs) (low : ∀ e ∈ xs, (xs.filter (R e)).length ≤ 5) : PeelTrace R xs xs
  | remove {xs rest tail} (e : α) (reorder : xs.Perm (e::rest)) (six : List α)
      (chosen : six.Sublist (rest.filter (R e))) (count : six.length = 6)
      (later : PeelTrace R rest tail) : PeelTrace R xs tail

def peel [DecidableEq α] (R : α → α → Bool) (loopless : ∀ i, R i i = false)
    (xs : List α) : (tail : List α) × PeelTrace R xs tail :=
  match found : xs.find? (fun e => 6 ≤ (xs.filter (R e)).length) with
  | none => ⟨xs,.stop xs (by
      intro e he
      have u := List.find?_eq_none.mp found e he
      simp only [decide_eq_true_eq] at u; omega)⟩
  | some e =>
    have he := List.mem_of_find?_eq_some found
    have deg := List.find?_some found
    let rest := xs.erase e
    have shorter : rest.length < xs.length := by
      dsimp [rest]; rw [List.length_erase_of_mem he]; have := List.length_pos_of_mem he; omega
    let ⟨tail,T⟩ := peel R loopless rest
    have perm := List.perm_cons_erase he
    have count : (xs.filter (R e)).length = (rest.filter (R e)).length := by
      simpa [loopless,rest] using (perm.filter (R e)).length_eq
    ⟨tail,.remove e perm ((rest.filter (R e)).take 6) (List.take_sublist ..)
      (by rw [List.length_take]; apply Nat.min_eq_left; simpa [rest,← count] using of_decide_eq_true deg) T⟩
termination_by xs.length

theorem peel_low {R : α → α → Bool} {xs tail} (t : PeelTrace R xs tail) :
    ∀ e ∈ tail, (tail.filter (R e)).length ≤ 5 := by induction t <;> assumption
end CrossingLemma
