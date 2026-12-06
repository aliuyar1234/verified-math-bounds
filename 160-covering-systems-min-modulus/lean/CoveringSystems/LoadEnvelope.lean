import CoveringSystems.Envelope

namespace CoveringSystems.Bellman

/-- The portion of the one-step operator depending on load and on the weighted future increment. -/
def scalar (δ a B : Rat) : Rat := max
  (Fibre.charge δ a + Fibre.goodDensity δ a * B) ((a-δ+B)*Fibre.cap δ)

theorem joint_scalar (δ a u x y : Rat) : joint δ a u x y = x + scalar δ a (u*(y-x)) := by
  unfold joint kernel scalar
  grind

private theorem scalar_large {δ a B : Rat} (h : δ ≤ a) : scalar δ a B = (a-δ+B)*Fibre.cap δ := by
  by_cases hh : a = δ
  · subst a; simp [scalar, Fibre.charge, Fibre.goodDensity]; grind
  · have hl : ¬ a ≤ δ := by grind
    simp [scalar, Fibre.charge, Fibre.goodDensity, hl]; grind

theorem scalar_correction {δ a B : Rat} (hd : δ < 1) :
    scalar δ a B = (a-δ+B)*Fibre.cap δ +
      (Fibre.cap δ-Fibre.goodDensity δ a)*max 0 (1-a-B) := by
  by_cases h : a ≤ δ
  · have ha := Fibre.cap_cancel (δ := a) (by grind)
    have hcap := Fibre.cap_cancel hd
    have hm := Fibre.cap_mono h hd
    have he : Fibre.cap a*B - (a-δ+B)*Fibre.cap δ = (Fibre.cap δ-Fibre.cap a)*(1-a-B) := by grind only
    simp only [scalar, Fibre.charge, Fibre.goodDensity, ite_eq_left h]
    by_cases hz : 0 ≤ 1-a-B
    · have hp := Rat.mul_nonneg (show 0 ≤ Fibre.cap δ-Fibre.cap a by grind) hz
      grind
    · have hp := Rat.mul_nonneg (show 0 ≤ Fibre.cap δ-Fibre.cap a by grind) (show 0 ≤ a+B-1 by grind)
      grind
  · rw [scalar_large (by grind), Fibre.goodDensity, ite_eq_right h]
    grind

/-- Increasing the load increases every increment in the scalar response variable. -/
theorem scalar_mixed {δ x y B C : Rat} (hδ : 0 ≤ δ) (hd : δ < 1) (hxy : x ≤ y) (hBC : B ≤ C) :
    scalar δ x C - scalar δ x B ≤ scalar δ y C - scalar δ y B := by
  simp only [scalar_correction hd]
  have capx := (Fibre.density_bounds (α := x) hδ hd).2.2
  have capy := (Fibre.density_bounds (α := y) hδ hd).2.2
  have hcap := Fibre.density_mono hd hxy
  let width (a : Rat) := max 0 (1-a-B) - max 0 (1-a-C)
  have hw : width y ≤ width x := by dsimp [width]; grind
  have hwy : 0 ≤ width y := by dsimp [width]; grind
  have h1 := Rat.mul_le_mul_of_nonneg_right (show Fibre.cap δ-Fibre.goodDensity δ y ≤
      Fibre.cap δ-Fibre.goodDensity δ x by grind) hwy
  have h2 := Rat.mul_le_mul_of_nonneg_left hw (show 0 ≤ Fibre.cap δ-Fibre.goodDensity δ x by grind)
  dsimp [width] at h1 h2
  grind only

private theorem reciprocal_support {a x : Rat} (ha : a < 1) (hx : x < 1) :
    Fibre.cap a + (Fibre.cap a)^2*(x-a) ≤ Fibre.cap x := by
  have h1 := Fibre.cap_cancel ha
  have h2 := Fibre.cap_cancel hx
  have h3 := Rat.pow_nonneg (Rat.le_of_lt (Fibre.cap_pos ha)) (n := 2)
  have h4 : 0 ≤ (x-a)^2 := by
    by_cases h : 0 ≤ x-a
    · exact Rat.pow_nonneg h
    · have := Rat.pow_nonneg (n := 2) (show 0 ≤ a-x by grind); grind only
  have hs := Rat.mul_nonneg h3 h4
  apply Rat.le_of_mul_le_mul_left (c := 1-x) _ (by grind)
  rw [h2]
  have h5 := congrArg (· * Fibre.cap a) h1
  have h6 := congrArg (· * (x-a)) h5
  grind only

/-- Every load has a supporting line of nonnegative slope on the whole domain. -/
theorem scalar_support {δ a B : Rat} (hd : δ < 1) (hB : 0 ≤ B) :
    ∃ slope : Rat, 0 ≤ slope ∧ ∀ z, scalar δ a B + slope*(z-a) ≤ scalar δ z B := by
  have hc := Fibre.cap_pos hd
  have affine : ∀ z, (z-δ+B)*Fibre.cap δ ≤ scalar δ z B := by intro z; unfold scalar; grind
  by_cases eq : scalar δ a B = (a-δ+B)*Fibre.cap δ
  · refine ⟨Fibre.cap δ, Rat.le_of_lt hc, ?_⟩
    intro z; have := affine z; rw [eq]; grind only
  · have ha : a < δ := by
      apply Classical.byContradiction
      intro h; exact eq (scalar_large (by grind))
    have ha' : a < 1 := by grind
    have ka := Fibre.cap_cancel ha'
    have kd := Fibre.cap_cancel hd
    have kp := Fibre.cap_pos ha'
    have km := Fibre.cap_mono (Rat.le_of_lt ha) hd
    have hval : scalar δ a B = Fibre.cap a*B := by
      simp [scalar, Fibre.charge, Fibre.goodDensity, Rat.le_of_lt ha] at *; grind
    have hdiff : 0 < (Fibre.cap δ-Fibre.cap a)*(1-a-B) := by
      have h := affine a
      rw [hval] at h
      have hn : Fibre.cap a*B ≠ (a-δ+B)*Fibre.cap δ := fun e => eq (hval.trans e)
      grind only
    have hBa : B ≤ 1-a := by
      apply Classical.byContradiction
      intro h
      have := Rat.mul_nonneg (show 0 ≤ Fibre.cap δ-Fibre.cap a by grind) (show 0 ≤ B+a-1 by grind)
      grind only
    let slope := B*(Fibre.cap a)^2
    have hs : 0 ≤ slope := Rat.mul_nonneg hB (Rat.pow_nonneg (Rat.le_of_lt kp))
    have hs' : slope ≤ Fibre.cap δ := by
      have h := Rat.mul_le_mul_of_nonneg_right hBa (Rat.pow_nonneg (n := 2) (Rat.le_of_lt kp))
      have h' := congrArg (· * Fibre.cap a) ka
      dsimp [slope]; grind only
    have inside : ∀ z, z ≤ δ → scalar δ a B + slope*(z-a) ≤ scalar δ z B := by
      intro z hz
      have hl := Rat.mul_le_mul_of_nonneg_right (reciprocal_support ha' (x := z) (by grind)) hB
      have hz' : Fibre.cap z*B ≤ scalar δ z B := by
        simp [scalar, Fibre.charge, Fibre.goodDensity, hz]; grind
      rw [hval]; dsimp [slope]; grind only
    refine ⟨slope, hs, ?_⟩
    intro z
    by_cases h : z ≤ δ
    · exact inside z h
    · have h1 := inside δ Rat.le_refl
      rw [scalar_large (Rat.le_refl (a := δ))] at h1
      have h2 := Rat.mul_le_mul_of_nonneg_right hs' (show 0 ≤ z-δ by grind)
      have h3 := affine z
      grind only

private theorem scalar_chord {δ B x m z : Rat} (hd : δ < 1) (hB : 0 ≤ B)
    (hl : x ≤ m) (hr : m ≤ z) :
    (z-x)*scalar δ m B ≤ (z-m)*scalar δ x B + (m-x)*scalar δ z B := by
  obtain ⟨s,_,hs⟩ := scalar_support (a := m) hd hB
  have h1 := Rat.mul_le_mul_of_nonneg_left (hs x) (show 0 ≤ z-m by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_left (hs z) (show 0 ≤ m-x by grind)
  grind only

theorem scalar_gain {δ B x y w : Rat} (hd : δ < 1) (hB : 0 ≤ B)
    (hxy : x ≤ y) (hw : 0 ≤ w) :
    scalar δ (x+w) B - scalar δ x B ≤ scalar δ (y+w) B - scalar δ y B := by
  by_cases h : x = y
  · subst y; exact Rat.le_refl
  · have h1 := scalar_chord (x := x) (m := x+w) (z := y+w) hd hB (by grind) (by grind)
    have h2 := scalar_chord (x := x) (m := y) (z := y+w) hd hB hxy (by grind)
    apply Rat.le_of_mul_le_mul_left (c := y+w-x) _ (by grind)
    grind only

theorem scalar_mono {δ B x y : Rat} (hd : δ < 1) (hB : 0 ≤ B) (hxy : x ≤ y) :
    scalar δ x B ≤ scalar δ y B := by
  obtain ⟨s,hs,hh⟩ := scalar_support (a := x) hd hB
  have h1 := hh y
  have h2 := Rat.mul_nonneg hs (show 0 ≤ y-x by grind)
  grind only

/-- `none` is the current load, and `some i` are the future columns. -/
def liftJoint (δ u : Rat) (F G : (ι → Rat) → Rat) (x : Option ι → Rat) : Rat :=
  joint δ (x none) u (F (fun i => x (some i))) (G (fun i => x (some i)))

/-- Full directional convexity of the one-prime envelope, including simultaneous changes
in the load and in several future columns. -/
theorem joint_increasingDifferences {δ u : Rat} (hδ : 0 ≤ δ) (hd : δ < 1)
    (hu : 0 ≤ u) (hu' : Fibre.cap δ*u ≤ 1) {F G : (ι → Rat) → Rat}
    (hf : IncreasingDifferences F) (hg : IncreasingDifferences G)
    (order : ∀ {x}, Nonneg x → F x ≤ G x)
    (inc : ∀ {x y}, Nonneg x → Below x y → G x - F x ≤ G y - F y) :
    IncreasingDifferences (liftJoint δ u F G) := by
  let cols (x : Option ι → Rat) := fun i => x (some i)
  let B (z : ι → Rat) := u*(G z-F z)
  have bpos {z} (hz : Nonneg z) : 0 ≤ B z := Rat.mul_nonneg hu (by have := order hz; grind)
  have bmono {x y} (hx : Nonneg x) (hxy : Below x y) : B x ≤ B y :=
    Rat.mul_le_mul_of_nonneg_left (inc hx hxy) hu
  have colP (a : Rat) := IncreasingDifferences.joint_columns (a := a) hf hg inc hδ hd hu hu'
  constructor
  · intro x y hx hxy
    have hcx : Nonneg (cols x) := fun i => hx (.some i)
    have hcxy : Below (cols x) (cols y) := fun i => hxy (.some i)
    have h1 := (colP (y none)).mono hcx hcxy
    have h2 := scalar_mono hd (bpos hcx) (hxy none)
    simp only [joint_scalar] at h1
    change joint δ (x none) u (F (cols x)) (G (cols x)) ≤ joint δ (y none) u (F (cols y)) (G (cols y))
    rw [joint_scalar, joint_scalar]
    dsimp [B] at h2
    grind only
  · intro x y w hx hxy hw
    let X := cols x; let Y := cols y; let W := cols w
    have hX : Nonneg X := fun i => hx (.some i)
    have hY : Nonneg Y := fun i => Rat.le_trans (hx (.some i)) (hxy (.some i))
    have hXY : Below X Y := fun i => hxy (.some i)
    have hW : Nonneg W := fun i => hw (.some i)
    let xw := shift X W; let yw := shift Y W
    have hxw : Nonneg xw := shift_nonneg hX hW
    have hwxy : B xw ≤ B yw := bmono hxw (shift_below hXY)
    have hbw : B Y ≤ B yw := bmono hY (below_shift hW)
    have h1 := (colP (x none)).gain hX hXY hW
    have h2 := scalar_mixed hδ hd (hxy none) hbw
    have h3 := scalar_gain hd (bpos hxw) (hxy none) (hw none)
    have h4 := scalar_mixed hδ hd (show y none ≤ y none + w none by have := hw none; grind) hwxy
    simp only [joint_scalar] at h1
    unfold liftJoint
    simp only [joint_scalar]
    change F xw + scalar δ (x none + w none) (B xw) - (F X + scalar δ (x none) (B X)) ≤
      F yw + scalar δ (y none + w none) (B yw) - (F Y + scalar δ (y none) (B Y))

    change F xw + scalar δ (x none) (B xw) - (F X + scalar δ (x none) (B X)) ≤
      F yw + scalar δ (x none) (B yw) - (F Y + scalar δ (x none) (B Y)) at h1
    grind only

end CoveringSystems.Bellman
