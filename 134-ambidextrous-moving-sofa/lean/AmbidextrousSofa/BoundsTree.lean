import AmbidextrousSofa.IntegerDual

namespace AmbidextrousSofa.IntegerDual

/-- A form can be an aperture position or any of the scalar forms in the
ordered model. Its bounds are integer grid coordinates. -/
structure Bounds where
  lo : Int
  hi : Int

def Bounds.contains (b : Bounds) (v : ℝ) : Prop := b.lo ≤ v ∧ v ≤ b.hi

def Bounds.tightenLower (b : Bounds) (k : Int) : Bounds := ⟨max b.lo k,b.hi⟩
def Bounds.tightenUpper (b : Bounds) (k : Int) : Bounds := ⟨b.lo,min b.hi k⟩

theorem Bounds.tightenLower_sound {b : Bounds} {v : ℝ} (hb : b.contains v)
    {k : Int} (hk : k ≤ v) : (b.tightenLower k).contains v := by
  exact ⟨by simpa [tightenLower] using (max_le hb.1 hk),hb.2⟩

theorem Bounds.tightenUpper_sound {b : Bounds} {v : ℝ} (hb : b.contains v)
    {k : Int} (hk : v ≤ k) : (b.tightenUpper k).contains v := by
  exact ⟨hb.1,by simpa [tightenUpper] using (le_min hb.2 hk)⟩

theorem Bounds.covers_split {b : Bounds} {v : ℝ} (hb : b.contains v) (k : Int) :
    (b.tightenUpper k).contains v ∨ (b.tightenLower k).contains v := by
  rcases le_total v (k:ℝ) with h | h
  · exact Or.inl (b.tightenUpper_sound hb h)
  · exact Or.inr (b.tightenLower_sound hb h)

/-- Each premise in a contraction group may use the old box. Taking the
intersection of all proved inequalities preserves every feasible point. -/
theorem simultaneous_contractions {ι α : Type*} (feasible : α → Prop)
    (old : α → Prop) (cuts : ι → α → Prop)
    (verified : ∀ i x, feasible x → old x → cuts i x) {x : α}
    (hx : feasible x) (hb : old x) : old x ∧ ∀ i, cuts i x :=
  ⟨hb,fun i => verified i x hx hb⟩

/-- Real affine constant and common grid denominator in a signed contraction. -/
theorem affine_contraction (ds : Dual) (b : Box) (x : Key → ℝ) (g v : Int)
    (obj : Terms) (hb : InBox b x)
    (rows : ∀ t ∈ ds, eval x t.2.terms ≤ (g : ℝ)*t.2.rhs)
    {scale offset cutoff val : ℝ} (hscale : 0 < scale)
    (objective : scale*(val-offset) ≤ (g:ℝ)*v+eval x obj)
    (check : (upper ds b g v obj : ℝ) ≤ scale*(cutoff-offset)) : val ≤ cutoff := by
  have hh := objective.trans ((upper_sound ds b x g v obj hb rows).trans check)
  exact (sub_le_sub_iff_right offset).mp ((mul_le_mul_iff_right₀ hscale).mp hh)

end AmbidextrousSofa.IntegerDual
