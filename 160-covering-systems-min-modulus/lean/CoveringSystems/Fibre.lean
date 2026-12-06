import CoveringSystems.Comparison

namespace CoveringSystems.Fibre

def cap (δ : Rat) : Rat := (1-δ)⁻¹

def charge (δ α : Rat) : Rat := if α ≤ δ then 0 else (α-δ) * cap δ

def goodDensity (δ α : Rat) : Rat := if α ≤ δ then cap α else cap δ

def badDensity (δ α : Rat) : Rat := if α ≤ δ then 0 else charge δ α / α

theorem cap_cancel {δ : Rat} (h : δ < 1) : (1-δ) * cap δ = 1 :=
  Rat.mul_inv_cancel _ (by grind)

theorem cap_pos {δ : Rat} (h : δ < 1) : 0 < cap δ := Rat.inv_pos.mpr (by grind)

theorem cap_mono {α δ : Rat} (h : α ≤ δ) (hd : δ < 1) : cap α ≤ cap δ := by
  have ha : α < 1 := by grind
  have h1 := cap_cancel ha
  have h2 := cap_cancel hd
  have h3 := Rat.mul_le_mul_of_nonneg_right (show 1-δ ≤ 1-α by grind) (Rat.le_of_lt (cap_pos ha))
  apply Rat.le_of_mul_le_mul_left (c := 1-δ) _ (by grind)
  grind

theorem bad_mass {δ α : Rat} (hd : 0 ≤ δ) : α * badDensity δ α = charge δ α := by
  by_cases h : α ≤ δ
  · simp [badDensity, charge, h]
  · have hc := Rat.div_mul_cancel (a := charge δ α) (b := α) (by grind)
    simp [badDensity, h]
    grind

theorem preserves_mass {δ α : Rat} (hd : 0 ≤ δ) (hd' : δ < 1) :
    (1-α) * goodDensity δ α + α * badDensity δ α = 1 := by
  rw [bad_mass hd]
  by_cases h : α ≤ δ
  · have := cap_cancel (δ := α) (by grind)
    simp [goodDensity, charge, h]
    grind
  · have := cap_cancel hd'
    simp [goodDensity, charge, h]
    grind

theorem density_bounds {δ α : Rat} (hd : 0 ≤ δ) (hd' : δ < 1) :
    0 ≤ badDensity δ α ∧ badDensity δ α ≤ goodDensity δ α ∧ goodDensity δ α ≤ cap δ := by
  by_cases h : α ≤ δ
  · have ha : α < 1 := by grind
    have := cap_pos ha
    have := cap_mono h hd'
    simp [badDensity, goodDensity, h]; grind
  · have ha : 0 < α := by grind
    have hag : 0 ≤ (α-δ)*cap δ := Rat.mul_nonneg (by grind) (Rat.le_of_lt (cap_pos hd'))
    have hb := bad_mass (α := α) hd
    have hp := Rat.mul_nonneg hd (Rat.le_of_lt (cap_pos hd'))
    simp only [charge, ite_eq_right h] at hb
    simp only [goodDensity, ite_eq_right h]
    constructor
    · apply Rat.le_of_mul_le_mul_left (c := α) _ ha
      grind
    · constructor
      · apply Rat.le_of_mul_le_mul_left (c := α) _ ha
        grind
      · exact Rat.le_refl

theorem density_mono {δ α a : Rat} (hd : δ < 1) (h : α ≤ a) :
    goodDensity δ α ≤ goodDensity δ a := by
  by_cases hu : a ≤ δ
  · have hl : α ≤ δ := by grind
    simp only [goodDensity, ite_eq_left hu, ite_eq_left hl]
    exact cap_mono h (by grind)
  · simp only [goodDensity, ite_eq_right hu]
    split
    · exact cap_mono (by assumption) hd
    · exact Rat.le_refl

/-- The probability multiplier at a point of a fibre with a given hit fraction. -/
def density (δ α : Rat) (hit : Bool) : Rat := if hit then badDensity δ α else goodDensity δ α

private theorem density_decomp (δ α : Rat) (b : Bool) :
    density δ α b = (1-flag b)*goodDensity δ α + flag b*badDensity δ α := by
  cases b <;> simp [density, flag] <;> grind

theorem mass_sub (μ : List (β × Rat)) (f g : β → Rat) :
    mass μ (fun x => f x - g x) = mass μ f - mass μ g := by
  induction μ with
  | nil => simp [mass]; grind
  | cons z zs ih => simp only [mass, ih]; grind

/-- The actual pointwise redistribution has total mass one, including empty or full bad sets. -/
theorem fibre_total (μ : List (β × Rat)) (hit : β → Bool) (unit : mass μ (fun _ => 1) = 1)
    {δ : Rat} (hd : 0 ≤ δ) (hd' : δ < 1) :
    let α := mass μ (fun x => flag (hit x))
    mass μ (fun x => density δ α (hit x)) = 1 := by
  dsimp only
  rw [mass_congr _ (fun x => density_decomp _ _ (hit x)), mass_add, mass_mul_right,
    mass_mul_right, mass_sub, unit]
  exact preserves_mass hd hd'

theorem fibre_bad (μ : List (β × Rat)) (hit : β → Bool) {δ : Rat} (hd : 0 ≤ δ) :
    let α := mass μ (fun x => flag (hit x))
    mass μ (fun x => flag (hit x) * density δ α (hit x)) = charge δ α := by
  dsimp only
  rw [mass_congr _ (g := fun x => flag (hit x) * badDensity δ (mass μ (fun y => flag (hit y)))) (fun x => by
    cases hit x <;> simp [flag, density]), mass_mul_right, bad_mass hd]

end CoveringSystems.Fibre
