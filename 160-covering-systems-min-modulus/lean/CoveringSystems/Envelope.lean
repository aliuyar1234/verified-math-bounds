import CoveringSystems.Bellman

namespace CoveringSystems

namespace IncreasingDifferences

variable {F G : (ι → Rat) → Rat}

private theorem affineSum (hf : IncreasingDifferences F) (hg : IncreasingDifferences G)
    {a b k : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IncreasingDifferences (fun x => k + a*F x + b*G x) where
  mono hx hxy := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (hf.mono hx hxy) ha
    have h2 := Rat.mul_le_mul_of_nonneg_left (hg.mono hx hxy) hb
    grind only
  gain hx hxy hw := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (hf.gain hx hxy hw) ha
    have h2 := Rat.mul_le_mul_of_nonneg_left (hg.gain hx hxy hw) hb
    grind only

/-- The branch difference decides when the upper envelope changes branches. -/
theorem max_of_ordered_gains (hf : IncreasingDifferences F) (hg : IncreasingDifferences G)
    (switch : ∀ {x y}, Nonneg x → Below x y → G x - F x ≤ G y - F y) :
    IncreasingDifferences (fun x => max (F x) (G x)) where
  mono hx hxy := by
    have hf' := hf.mono hx hxy
    have hg' := hg.mono hx hxy
    grind
  gain {x y w} hx hxy hw := by
    have h1 := hf.gain hx hxy hw
    have h2 := hg.gain hx hxy hw
    have hy : Nonneg y := fun i => Rat.le_trans (hx i) (hxy i)
    have h3 := switch hy (below_shift (x := y) hw)
    have h4 := switch (shift_nonneg hx hw) (shift_below (w := w) hxy)
    grind

/-- Directional convexity in all future columns, for either branch and for their maximum. -/
theorem joint_columns (hf : IncreasingDifferences F) (hg : IncreasingDifferences G)
    (inc : ∀ {x y}, Nonneg x → Below x y → G x - F x ≤ G y - F y)
    {δ a u : Rat} (hd : 0 ≤ δ) (hd' : δ < 1) (hu : 0 ≤ u) (hu' : Fibre.cap δ*u ≤ 1) :
    IncreasingDifferences (fun x => Bellman.joint δ a u (F x) (G x)) := by
  have ⟨hl, hm, hc⟩ := Fibre.density_bounds (α := a) hd hd'
  have hpos := Rat.mul_nonneg (Rat.le_trans hl hm) hu
  have hfull := Rat.mul_nonneg (Rat.le_trans (Rat.le_trans hl hm) hc) hu
  have hle := Rat.mul_le_mul_of_nonneg_right hc hu
  have h1 := affineSum (k := Fibre.charge δ a) hf hg (show 0 ≤ 1-Fibre.goodDensity δ a*u by grind) hpos
  have h2 := affineSum (k := (a-δ)*Fibre.cap δ) hf hg (show 0 ≤ 1-Fibre.cap δ*u by grind) hfull
  simp only [Rat.add_assoc] at h1 h2
  apply max_of_ordered_gains h1 h2
  intro x y hx hxy
  have H := Rat.mul_le_mul_of_nonneg_left (inc hx hxy)
    (show 0 ≤ (Fibre.cap δ-Fibre.goodDensity δ a)*u from Rat.mul_nonneg (by grind) hu)
  grind only

end IncreasingDifferences
end CoveringSystems
