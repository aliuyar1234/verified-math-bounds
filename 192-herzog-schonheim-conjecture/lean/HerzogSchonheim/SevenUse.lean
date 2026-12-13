module

public import HerzogSchonheim.SevenRules

/-! # Using a common point when the ordinary union estimate is short by one -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7.Costs

variable {F : Family} {k n : ℕ} {l m : Row}

theorem widen (h : Low F m k) (t : Row) (hs : ∀ i ∈ m, i ∈ t) : Low F t k :=
  finish h ⟨hs,le_rfl⟩

theorem against (h : Low F m k) (hl : (pile F l).ncard + 7 < n)
    (ht : (∀ i ∈ m, i ∈ l) ∧ n ≤ k+7) : False :=
  hl.not_ge (ht.2.trans (Nat.add_le_add_right (finish h ⟨ht.1,le_rfl⟩) _))

end HerzogSchonheim.Exponents.Alt7.Costs
