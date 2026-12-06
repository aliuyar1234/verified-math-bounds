import CoveringSystems.Fibre

namespace CoveringSystems

def NestedAt (cs : List (Cylinder α ι)) (a : α) : Prop :=
  cs.Pairwise (fun c d => d.hit a = true → c.hit a = true)

private theorem all_miss_at (F : (ι → Rat) → Rat) (cs : List (Cylinder α ι)) (a : α)
    (h : ∀ c ∈ cs, c.hit a = false) (x y : ι → Rat) :
    actual cs x a = x ∧ indicatorGains F cs y a = 0 := by
  induction cs generalizing y with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    have hz := h c (by simp)
    obtain ⟨ha,hg⟩ := ih (fun d hd => h d (by simp [hd])) (shift y c.column)
    simp [actual, indicatorGains, hz, flag, ha, hg]; grind

private theorem nested_exact_at (F : (ι → Rat) → Rat) (cs : List (Cylinder α ι)) (a : α)
    (h : NestedAt cs a) (x : ι → Rat) :
    F (actual cs x a) - F x = indicatorGains F cs x a := by
  induction cs generalizing x with
  | nil => simp [actual, indicatorGains]; grind
  | cons c cs ih =>
    have ⟨hh,ht⟩ := List.pairwise_cons.mp h
    cases he : c.hit a with
    | false =>
      have hn : ∀ d ∈ cs, d.hit a = false := by intro d hd; have := hh d hd; grind
      have ⟨ha,hg⟩ := all_miss_at F cs a hn x (shift x c.column)
      simp [actual, indicatorGains, he, flag, ha, hg]; grind
    | true =>
      have := ih ht (shift x c.column)
      simp [actual, indicatorGains, he, flag]; grind only

private theorem mean_indicator_exact (μ : List (α × Rat)) (F : (ι → Rat) → Rat)
    (cs : List (Cylinder α ι)) (h : ∀ c ∈ cs, mass μ (fun a => flag (c.hit a)) = c.cap) (x : ι → Rat) :
    mass μ (indicatorGains F cs x) = nested F cs x := by
  induction cs generalizing x with
  | nil =>
    change mass μ (fun _ => 0) = 0
    induction μ with
    | nil => rfl
    | cons z zs ih => simp [mass] at *; grind
  | cons c cs ih =>
    change mass μ (fun a => _ + _) = _
    rw [mass_add, mass_mul_right, h c (by simp), ih (fun d hd => h d (by simp [hd]))]
    rfl

/-- Under a law whose positive indicators form an initial segment, the comparison is exact. -/
theorem nested_value (μ : List (α × Rat)) (F : (ι → Rat) → Rat) (cs : List (Cylinder α ι))
    (hn : ∀ a, NestedAt cs a) (hc : ∀ c ∈ cs, mass μ (fun a => flag (c.hit a)) = c.cap)
    (x : ι → Rat) : mass μ (fun a => F (actual cs x a)-F x) = nested F cs x := by
  rw [mass_congr _ (fun a => nested_exact_at F cs a (hn a) x), mean_indicator_exact μ F cs hc]

def replaceHit (event : Cylinder α ι → β → Bool) (c : Cylinder α ι) : Cylinder β ι :=
  ⟨event c, c.column, c.nonneg, c.cap⟩

private theorem nested_replace (F : (ι → Rat) → Rat) (cs : List (Cylinder α ι)) (x : ι → Rat)
    (ev : Cylinder α ι → β → Bool) : nested F (cs.map (replaceHit ev)) x = nested F cs x := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih => simp [nested, replaceHit, ih]

/-- Replacing all residue constraints on one coordinate by aligned exponent thresholds. -/
theorem coordinate_comparison {F : (ι → Rat) → Rat} (hF : IncreasingDifferences F)
    {μ : List (α × Rat)} (hμ : Positive μ) (cs : List (Cylinder α ι))
    (hc : ∀ c ∈ cs, mass μ (fun a => flag (c.hit a)) ≤ c.cap)
    (ν : List (β × Rat)) (ev : Cylinder α ι → β → Bool)
    (hn : ∀ b, NestedAt (cs.map (replaceHit ev)) b)
    (hr : ∀ c ∈ cs, mass ν (fun b => flag (ev c b)) = c.cap) (x : ι → Rat) (hx : Nonneg x) :
    mass μ (fun a => F (actual cs x a)-F x) ≤
      mass ν (fun b => F (actual (cs.map (replaceHit ev)) x b)-F x) := by
  have hre : ∀ c ∈ cs.map (replaceHit ev), mass ν (fun b => flag (c.hit b)) = c.cap := by
    intro d hd; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd; exact hr c hc
  rw [nested_value ν F _ hn hre, nested_replace]
  exact nested_dominates hF hμ cs hc x hx

end CoveringSystems
