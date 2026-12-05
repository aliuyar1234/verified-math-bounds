import Domination.Profiles
import Domination.Sums

namespace Domination.Counting

/-- Each row contains the marked blues of one isolate. Outcomes choose one
    entry from each row, keeping multiplicities. -/
def outcomes : List (List α) → List (List α)
  | [] => [[]]
  | row::rows => row.flatMap fun x => (outcomes rows).map (x :: ·)

private theorem flatMap_count (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = sumOver l (fun x => (f x).countP p) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem number_avoiding (rows : List (List α)) (p : α → Bool) :
    (outcomes rows).countP (fun σ => !(σ.any p)) =
      (rows.map (fun row => row.countP (fun x => !p x))).prod := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [outcomes, flatMap_count, List.map_cons, List.prod_cons]
    suffices h : ∀ l : List α,
        sumOver l (fun x => ((outcomes rows).map (x :: ·)).countP (fun σ => !(σ.any p))) =
        l.countP (fun x => !p x) * ((outcomes rows).countP (fun σ => !(σ.any p))) by
      rw [h, ih]
    intro l
    induction l with
    | nil => simp
    | cons x xs hxs =>
      rw [sumOver_cons, hxs]
      cases hx : p x <;>
        simp [List.countP_map, Function.comp_def, hx, Nat.add_mul, Nat.add_comm]

private theorem union_count (l : List α) (p q : α → Bool) :
    l.countP (fun x => p x || q x) + l.countP (fun x => p x && q x) =
    l.countP p + l.countP q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega

private theorem count_compl (l : List α) (p : α → Bool) :
    l.countP (fun x => !p x) + l.countP p = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases hp : p x <;> simp [hp] <;> omega

private theorem avoid_either (l : List α) (p q : α → Bool) :
    (!(l.any p) && !(l.any q)) = !(l.any (fun x => p x || q x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq, ih]

def profileOf (rows : List (List α)) (p q : α → Bool) : Profiles.Profile :=
  rows.map fun row => (row.countP p, row.countP q)

/-- Counts assignments that leave at least one endpoint uncovered. A single
    choice can hit either endpoint of this edge, and its two options are disjoint. -/
theorem missed_edge_count (rows : List (List α)) (d : Nat) (p q : α → Bool)
    (hlen : ∀ row ∈ rows, row.length = d)
    (hdisj : ∀ row ∈ rows, ∀ x ∈ row, (p x && q x) = false) :
    (outcomes rows).countP (fun σ => !(σ.any p) || !(σ.any q)) =
      Profiles.miss d (profileOf rows p q) := by
  have hc := union_count (outcomes rows) (fun σ => !(σ.any p)) (fun σ => !(σ.any q))
  simp only [avoid_either, number_avoiding] at hc
  have single (f : α → Bool) (row) (hr : row ∈ rows) :
      row.countP (fun x => !f x) = d-row.countP f := by
    have := count_compl row f
    specialize hlen row hr
    omega
  have double (row) (hr : row ∈ rows) :
      row.countP (fun x => !(p x || q x)) = d-row.countP p-row.countP q := by
    have ht := union_count row p q
    have hz : row.countP (fun x => p x && q x) = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx
      rw [hdisj row hr x hx]
      decide
    have hu := single (fun x => p x || q x) row hr
    omega
  unfold Profiles.miss Profiles.choices profileOf
  simp only [List.map_map, Function.comp_def]
  rw [List.map_congr_left (fun x hx => (single p x hx).symm),
      List.map_congr_left (fun x hx => (single q x hx).symm),
      List.map_congr_left (fun x hx => (double x hx).symm)]
  exact Nat.eq_sub_of_add_eq hc

theorem number_outcomes (rows : List (List α)) (d : Nat)
    (hlen : ∀ row ∈ rows, row.length = d) : (outcomes rows).length = d^rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have h := ih (fun x hx => hlen x (by simp [hx]))
    have hr := hlen row (by simp)
    simp only [outcomes, List.length_flatMap, List.length_map]
    change sumOver row (fun _ => (outcomes rows).length) = _
    simp [sumOver_const, h, hr, Nat.pow_succ]

/-- Adds per-component expected-cost bounds without any independence
    assumption between components, then extracts a single affordable outcome. -/
theorem affordable_completion (samples : List α) (components : List β)
    (nonempty : samples ≠ []) (cost : α → β → Nat) (charge : β → Nat) (T : Nat)
    (h : ∀ c ∈ components, T*sumOver samples (cost · c) ≤ charge c*samples.length) :
    ∃ a ∈ samples, T*sumOver components (cost a) ≤ sumOver components charge := by
  apply exists_affordable nonempty
  rw [sumOver_swap, ← sumOver_mul]
  have hb := sumOver_le components h
  have he : sumOver components (fun c => charge c*samples.length) =
      sumOver components charge * samples.length := by
    simpa [Nat.mul_comm] using sumOver_mul components samples.length charge
  exact he ▸ hb

end Domination.Counting
