import AcyclicIndex.FiniteGraph
import AcyclicIndex.Probability

namespace AcyclicIndex

/-- A fixed sequence of edge writes, with a choice among the first cap legal
colors. Taking cap = q uses the whole palette. The no-option branch records
a stopped write; for the graphs below every scheduled write has options. -/
def writes (table : List Constraints) (q cap : Nat) :
    List Nat → State → Tree State
  | [], s => .leaf s
  | e::es, s =>
    Tree.uniform ((choices table q s e).take cap)
      (.leaf s) (fun c => writes table q cap es (s.set e (c+1)))

private theorem uniform_mean_const (xs : List α) (fail : Tree β)
    (k : α → Tree β) (r : β → ℚ) (v : ℚ) (hf : fail.mean r = v)
    (h : ∀ x ∈ xs, (k x).mean r = v) : (Tree.uniform xs fail k).mean r = v := by
  cases xs with
  | nil => exact hf
  | cons a as =>
    simp only [Tree.uniform, Tree.mean]
    simp_rw [h _ (List.getElem_mem ..)]
    simp
    field_simp

theorem writes_preserve (table : List Constraints) (q cap probe : Nat)
    (es : List Nat) (s : State) (r : Nat → ℚ) (h : probe ∉ es) :
    (writes table q cap es s).mean (fun t => r (hue t probe)) = r (hue s probe) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have hne : probe ≠ e := fun he => h (by simp [he])
    have hrest : probe ∉ es := fun he => h (List.mem_cons_of_mem _ he)
    apply uniform_mean_const _ _ _ _ _ rfl
    intro x _
    rw [ih _ hrest]
    simp [hue, Ne.symm hne, Tree.mean]

/-- Probability of the single path that performs the given labeled writes. -/
def pathWeight (table : List Constraints) (q cap : Nat) :
    List (Nat × Nat) → State → ℚ
  | [], _ => 1
  | (e,c)::ws, s =>
    let opts := (choices table q s e).take cap
    if c ∈ opts then pathWeight table q cap ws (s.set e (c+1)) / opts.length else 0

def applyWrites (ws : List (Nat × Nat)) (s : State) : State :=
  ws.foldl (fun t (e,c) => t.set e (c+1)) s

theorem path_lower (table : List Constraints) (q cap : Nat)
    (ws : List (Nat × Nat)) (s : State) (r : State → ℚ) (hr : ∀ t, 0 ≤ r t)
    (hit : r (applyWrites ws s) = 1) :
    pathWeight table q cap ws s ≤ (writes table q cap (ws.map Prod.fst) s).mean r := by
  induction ws generalizing s with
  | nil => exact le_of_eq hit.symm
  | cons w ws ih =>
    obtain ⟨e,c⟩ := w
    simp only [pathWeight]
    split_ifs with hc
    · exact le_trans (div_le_div_of_nonneg_right (ih _ hit) (by positivity))
        (Tree.uniform_lower hr _ _ _ c hc)
    · exact Tree.mean_nonneg _ hr

end AcyclicIndex
