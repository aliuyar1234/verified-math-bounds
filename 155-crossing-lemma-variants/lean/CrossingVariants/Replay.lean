import CrossingVariants.Sampling
namespace CrossingVariants

/-- Greedy deletion in an arbitrary finite conflict graph. -/
inductive PeelTrace (r : Nat) (R : α → α → Bool) : List α → List α → Type where
  | stop (xs) (low : ∀ e ∈ xs, (xs.filter (R e)).length < r) : PeelTrace r R xs xs
  | remove {xs rest tail} (e : α) (reorder : xs.Perm (e::rest)) (marks : List α)
      (chosen : marks.Sublist (rest.filter (R e))) (count : marks.length = r)
      (later : PeelTrace r R rest tail) : PeelTrace r R xs tail

def peel (r : Nat) [DecidableEq α] (R : α → α → Bool) (loopless : ∀ i, R i i = false)
    (xs : List α) : (tail : List α) × PeelTrace r R xs tail :=
  match found : xs.find? (fun e => r ≤ (xs.filter (R e)).length) with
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
    let ⟨tail,T⟩ := peel r R loopless rest
    have perm := List.perm_cons_erase he
    have count : (xs.filter (R e)).length = (rest.filter (R e)).length := by
      simpa [loopless,rest] using (perm.filter (R e)).length_eq
    ⟨tail,.remove e perm ((rest.filter (R e)).take r) (List.take_sublist ..)
      (by rw [List.length_take]; apply Nat.min_eq_left; simpa [rest,← count] using of_decide_eq_true deg) T⟩
termination_by xs.length

theorem peel_low {R : α → α → Bool} {xs tail} (t : PeelTrace r R xs tail) :
    ∀ e ∈ tail, (tail.filter (R e)).length < r := by induction t <;> assumption
end CrossingVariants
