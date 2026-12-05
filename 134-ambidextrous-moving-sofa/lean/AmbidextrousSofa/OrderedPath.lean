import AmbidextrousSofa.PartitionEnergy
import AmbidextrousSofa.CutPerturbation

namespace AmbidextrousSofa.Ordered
open Set MeasureTheory

structure Span (α : Type*) where
  label : α
  lo : ℝ
  hi : ℝ

def adjacent {α : Type*} (r : ℝ) : ℝ → List (Span α) → Prop
  | l, [] => l=r
  | l, p::ps => p.lo=l ∧ adjacent r p.hi ps

def spans {α : Type*} {k : ℕ} (p : Fin (k+1) → ℝ) (tag : Fin k → α) : List (Span α) :=
  List.ofFn fun i => ⟨tag i,p i.castSucc,p i.succ⟩

theorem spans_adjacent {α : Type*} (k : ℕ) (p : Fin (k+1) → ℝ) (tag : Fin k → α) :
    adjacent (p (Fin.last k)) (p 0) (spans p tag) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [spans,List.ofFn_succ]
    refine ⟨rfl,?_⟩
    exact ih (fun i => p i.succ) (fun i => tag i.succ)

theorem filter_adjacent {α : Type*} (xs : List (Span α)) (l r : ℝ) (h : adjacent r l xs)
    (ord : ∀ s ∈ xs, s.lo ≤ s.hi) :
    adjacent r l (xs.filter fun s => s.lo < s.hi) := by
  induction xs generalizing l with
  | nil => exact h
  | cons s xs ih =>
    have ht := ih s.hi h.2 (fun t ht => ord t (List.mem_cons_of_mem _ ht))
    by_cases hlt : s.lo<s.hi
    · simpa only [List.filter_cons,decide_eq_true hlt,ite_true,adjacent] using And.intro h.1 ht
    · have he := (ord s (by simp)).antisymm (le_of_not_gt hlt)
      simpa [hlt,← h.1,he] using ht

theorem map_spans_filter {α β : Type*} (xs : List (Span α)) (F : ℝ → ℝ)
    (tag : α → β) (strict : ∀ s ∈ xs, s.lo < s.hi ↔ F s.lo < F s.hi) :
    ((xs.map (fun s => Span.mk (tag s.label) (F s.lo) (F s.hi))).filter fun s => s.lo < s.hi) =
      (xs.filter fun s => s.lo<s.hi).map (fun s => Span.mk (tag s.label) (F s.lo) (F s.hi)) := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    have hh := strict s (by simp)
    have ht := ih (fun u hu => strict u (List.mem_cons_of_mem _ hu))
    by_cases h : s.lo<s.hi <;> simp [h,← hh,ht]

private theorem boundary_sum' {α : Type*} (rise fall : α → ℝ → ℝ)
    (cut : α → α → ℝ) (s : Span α) (ss : List (Span α)) (r : ℝ)
    (h : adjacent r s.hi ss)
    (next : ∀ k j : Span α, k ∈ s::ss → j ∈ s::ss → k.hi=j.lo →
      cut k.label j.label = fall k.label k.hi-rise j.label j.lo) :
    ((s::ss).map (fun k => fall k.label k.hi-rise k.label k.lo)).sum =
      -rise s.label s.lo+fall ((s::ss).getLast (by simp)).label r+
      switchCosts cut ((s::ss).map Span.label) := by
  induction ss generalizing s with
  | nil => change _ = _ + fall s.label r + 0; rw [← h]; simp; ring
  | cons j ss ih =>
    have he := next s j (by simp) (by simp) h.1.symm
    have hh := ih j h.2 (fun k j' hk hj hkj => next k j' (List.mem_cons_of_mem _ hk)
      (List.mem_cons_of_mem _ hj) hkj)
    simp only [List.map_cons,List.sum_cons,List.getLast_cons_cons,switchCosts] at ⊢
    change fall s.label s.hi-rise s.label s.lo+
      ((j::ss).map (fun k => fall k.label k.hi-rise k.label k.lo)).sum = _
    change ((j::ss).map (fun k => fall k.label k.hi-rise k.label k.lo)).sum =
      -rise j.label j.lo + fall ((j::ss).getLast (by simp)).label r +
        switchCosts cut (j.label::ss.map Span.label) at hh
    linarith only [hh,he]

/-- At a partition, only the end arms and the differences of primitives
across adjacent labels contribute in addition to the peak energies. -/
theorem boundary_sum {α : Type*} (rise fall : α → ℝ → ℝ)
    (cut : α → α → ℝ) (s : Span α) (ss : List (Span α)) (l r : ℝ)
    (h : adjacent r l (s::ss))
    (next : ∀ k j : Span α, k ∈ s::ss → j ∈ s::ss → k.hi=j.lo →
      cut k.label j.label = fall k.label k.hi-rise j.label j.lo) :
    ((s::ss).map (fun k => fall k.label k.hi-rise k.label k.lo)).sum =
      -rise s.label l+fall ((s::ss).getLast (by simp)).label r+
      switchCosts cut ((s::ss).map Span.label) := by
  rw [← h.1]
  exact boundary_sum' rise fall cut s ss r h.2 next

end AmbidextrousSofa.Ordered
