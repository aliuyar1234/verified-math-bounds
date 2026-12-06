import Std

namespace CoveringSystems

private theorem add_bounds {a b c d : Rat} (h : a ≤ b) (k : c ≤ d) : a + c ≤ b + d := by grind

/-- A finite nonnegative measure with possibly unnormalized weights. -/
def mass (μ : List (α × Rat)) (f : α → Rat) : Rat :=
  match μ with
  | [] => 0
  | (x,w) :: xs => w * f x + mass xs f

def Positive (μ : List (α × Rat)) : Prop := ∀ z ∈ μ, 0 ≤ z.2

theorem mass_congr (μ : List (α × Rat)) {f g : α → Rat} (h : ∀ x, f x = g x) :
    mass μ f = mass μ g := by
  induction μ with
  | nil => rfl
  | cons z zs ih => simp only [mass, h, ih]

theorem mass_mono {μ : List (α × Rat)} (hμ : Positive μ) {f g : α → Rat}
    (h : ∀ x, f x ≤ g x) : mass μ f ≤ mass μ g := by
  induction μ with
  | nil => exact Rat.le_refl
  | cons z zs ih =>
    exact add_bounds (Rat.mul_le_mul_of_nonneg_left (h z.1) (hμ z (by simp)))
      (ih (fun u hu => hμ u (by simp [hu])))

theorem mass_add (μ : List (α × Rat)) (f g : α → Rat) :
    mass μ (fun x => f x + g x) = mass μ f + mass μ g := by
  induction μ with
  | nil => simp [mass] <;> grind
  | cons z zs ih => simp only [mass, ih]; grind

theorem mass_mul_right (μ : List (α × Rat)) (f : α → Rat) (k : Rat) :
    mass μ (fun x => f x * k) = mass μ f * k := by
  induction μ with
  | nil => simp [mass] <;> grind
  | cons z zs ih => simp only [mass, ih]; grind

def flag (b : Bool) : Rat := if b then 1 else 0

def Below (x y : ι → Rat) : Prop := ∀ i, x i ≤ y i

def shift (x w : ι → Rat) : ι → Rat := fun i => x i + w i

structure Cylinder (α ι : Type) where
  hit : α → Bool
  column : ι → Rat
  nonneg : ∀ i, 0 ≤ column i
  cap : Rat

def Nonneg (x : ι → Rat) : Prop := ∀ i, 0 ≤ x i

theorem shift_nonneg {x w : ι → Rat} (hx : Nonneg x) (hw : Nonneg w) : Nonneg (shift x w) :=
  fun i => Rat.add_nonneg (hx i) (hw i)

theorem below_shift {x w : ι → Rat} (hw : Nonneg w) : Below x (shift x w) := by
  intro i; have := hw i; unfold shift; grind

theorem shift_below {x y w : ι → Rat} (h : Below x y) : Below (shift x w) (shift y w) :=
  fun i => add_bounds (h i) Rat.le_refl

structure IncreasingDifferences (F : (ι → Rat) → Rat) : Prop where
  mono : ∀ {x y}, Nonneg x → Below x y → F x ≤ F y
  gain : ∀ {x y w}, Nonneg x → Below x y → Nonneg w →
    F (shift x w) - F x ≤ F (shift y w) - F y

/-- Add just the columns whose residue constraints hold at the chosen point. -/
def actual (cs : List (Cylinder α ι)) (x : ι → Rat) (a : α) : ι → Rat :=
  match cs with
  | [] => x
  | c :: tail => actual tail (if c.hit a then shift x c.column else x) a

/-- The expected increments of the nested comparison, in list order. -/
def nested (F : (ι → Rat) → Rat) (cs : List (Cylinder α ι)) (y : ι → Rat) : Rat :=
  match cs with
  | [] => 0
  | c :: tail => c.cap * (F (shift y c.column) - F y) + nested F tail (shift y c.column)

def indicatorGains (F : (ι → Rat) → Rat) (cs : List (Cylinder α ι))
    (y : ι → Rat) (a : α) : Rat :=
  match cs with
  | [] => 0
  | c :: tail => flag (c.hit a) * (F (shift y c.column) - F y) +
      indicatorGains F tail (shift y c.column) a

variable {α ι : Type} {F : (ι → Rat) → Rat}

private theorem actual_bound (hF : IncreasingDifferences F) (cs : List (Cylinder α ι))
    {x y : ι → Rat} (hx : Nonneg x) (hxy : Below x y) (a : α) :
    F (actual cs x a) - F x ≤ indicatorGains F cs y a := by
  induction cs generalizing x y with
  | nil => simp [actual, indicatorGains] <;> grind
  | cons c tail ih =>
    cases hh : c.hit a with
    | false =>
      have h := ih (x := x) (y := shift y c.column) hx (fun i => by
        have := hxy i; have := c.nonneg i; unfold shift; grind)
      simp [actual, indicatorGains, hh, flag]
      grind
    | true =>
      have h := ih (x := shift x c.column) (y := shift y c.column) (shift_nonneg hx c.nonneg) (shift_below hxy)
      have hd := hF.gain hx hxy c.nonneg
      simp [actual, indicatorGains, hh, flag]
      grind

private theorem mean_indicatorGains (hF : IncreasingDifferences F) (μ : List (α × Rat))
    (cs : List (Cylinder α ι)) (caps : ∀ c ∈ cs, mass μ (fun a => flag (c.hit a)) ≤ c.cap)
    (y : ι → Rat) (hy : Nonneg y) : mass μ (indicatorGains F cs y) ≤ nested F cs y := by
  induction cs generalizing y with
  | nil =>
    change mass μ (fun _ => 0) ≤ 0
    induction μ with
    | nil => simp [mass] <;> grind
    | cons z zs ih => simp [mass] at *; grind
  | cons c tail ih =>
    have hd : 0 ≤ F (shift y c.column) - F y := by
      apply (Rat.le_iff_sub_nonneg ..).mp
      apply hF.mono hy
      intro i
      have := c.nonneg i
      unfold shift
      grind
    change mass μ (fun a => _ + _) ≤ _
    rw [mass_add, mass_mul_right]
    exact add_bounds (Rat.mul_le_mul_of_nonneg_right (caps c (by simp)) hd)
      (ih (fun d hd => caps d (by simp [hd])) _ (shift_nonneg hy c.nonneg))

/-- The simultaneous cylinder comparison used when removing one CRT coordinate. -/
theorem nested_dominates (hF : IncreasingDifferences F) {μ : List (α × Rat)} (hμ : Positive μ)
    (cs : List (Cylinder α ι)) (caps : ∀ c ∈ cs, mass μ (fun a => flag (c.hit a)) ≤ c.cap)
    (x : ι → Rat) (hx : Nonneg x) : mass μ (fun a => F (actual cs x a) - F x) ≤ nested F cs x := by
  exact Rat.le_trans (mass_mono hμ (fun a => actual_bound hF cs hx (fun _ => Rat.le_refl) a))
    (mean_indicatorGains hF μ cs caps x hx)

end CoveringSystems
