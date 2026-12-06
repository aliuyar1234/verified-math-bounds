import CoveringSystems.Fibre

namespace CoveringSystems

/-- The state is the exposed prefix. Each step supplies its conditional distribution. -/
structure SieveStep (σ : Type) where
  fibre : σ → List (σ × Rat)
  positive : ∀ s, Positive (fibre s)
  total : ∀ s, mass (fibre s) (fun _ => 1) = 1
  hit : σ → σ → Bool
  δ : Rat
  δNonneg : 0 ≤ δ
  δLt : δ < 1

namespace SieveStep

def load (b : SieveStep σ) (s : σ) : Rat := mass (b.fibre s) (fun t => flag (b.hit s t))

def tilt (b : SieveStep σ) (s t : σ) : Rat := Fibre.density b.δ (b.load s) (b.hit s t)

def average (b : SieveStep σ) (s : σ) (f : σ → Rat) : Rat :=
  mass (b.fibre s) (fun t => f t * b.tilt s t)

theorem tilt_nonneg (b : SieveStep σ) (s t : σ) : 0 ≤ b.tilt s t := by
  have ⟨hl, hm, _⟩ := Fibre.density_bounds (α := b.load s) b.δNonneg b.δLt
  unfold tilt Fibre.density
  split
  · exact hl
  · exact Rat.le_trans hl hm

theorem average_one (b : SieveStep σ) (s : σ) : b.average s (fun _ => 1) = 1 := by
  simpa [average, tilt, load] using Fibre.fibre_total (b.fibre s) (b.hit s) (b.total s) b.δNonneg b.δLt

theorem average_hit (b : SieveStep σ) (s : σ) :
    b.average s (fun t => flag (b.hit s t)) = Fibre.charge b.δ (b.load s) :=
  Fibre.fibre_bad _ _ b.δNonneg

theorem average_add (b : SieveStep σ) (s : σ) (f g : σ → Rat) :
    b.average s (fun t => f t + g t) = b.average s f + b.average s g := by
  unfold average
  rw [mass_congr _ (fun t => Rat.add_mul (f t) (g t) _), mass_add]

private theorem mass_mono_on {μ : List (σ × Rat)} (hp : Positive μ) {f g : σ → Rat}
    (h : ∀ a ∈ μ, f a.1 ≤ g a.1) : mass μ f ≤ mass μ g := by
  induction μ with
  | nil => exact Rat.le_refl
  | cons z zs ih =>
    have ht := ih (fun v hv => hp v (by simp [hv])) (fun v hv => h v (by simp [hv]))
    have hh := Rat.mul_le_mul_of_nonneg_left (h z (by simp)) (hp z (by simp))
    simp only [mass]
    grind

theorem average_mono_on (b : SieveStep σ) (s : σ) {f g : σ → Rat}
    (h : ∀ z ∈ b.fibre s, f z.1 ≤ g z.1) : b.average s f ≤ b.average s g :=
  mass_mono_on (b.positive s) (fun z hz => Rat.mul_le_mul_of_nonneg_right (h z hz) (b.tilt_nonneg _ _))

theorem average_zero (b : SieveStep σ) (s : σ) : b.average s (fun _ => 0) = 0 := by
  have h := b.average_add s (fun _ => 0) (fun _ => 0)
  simp only [Rat.add_zero] at h
  grind

end SieveStep

/-- Every realization meets at least one of the designated stages. -/
def PathCovered : List (SieveStep σ) → σ → Prop
  | [], _ => False
  | b :: bs, s => ∀ z ∈ b.fibre s, b.hit s z.1 = true ∨ PathCovered bs z.1

/-- Expected sum of bad-stage indicators under the fibre redistributions. -/
def coveringCharge : List (SieveStep σ) → σ → Rat
  | [], _ => 0
  | b :: bs, s => Fibre.charge b.δ (b.load s) + b.average s (coveringCharge bs)

private theorem charge_step_nonneg (b : SieveStep σ) (s : σ) : 0 ≤ Fibre.charge b.δ (b.load s) := by
  rw [← b.average_hit, ← b.average_zero s]
  apply b.average_mono_on
  intro z _
  cases b.hit s z.1 <;> decide

theorem coveringCharge_nonneg (bs : List (SieveStep σ)) (s : σ) : 0 ≤ coveringCharge bs s := by
  induction bs generalizing s with
  | nil => exact Rat.le_refl
  | cons b bs ih =>
    have h := b.average_mono_on s (f := fun _ => 0) (g := coveringCharge bs) (fun z _ => ih _)
    rw [b.average_zero] at h
    exact Rat.add_nonneg (charge_step_nonneg b s) h

/-- A cover forces a total charge of at least one for every valid choice of distortions. -/
theorem one_le_coveringCharge {bs : List (SieveStep σ)} {s : σ} (hc : PathCovered bs s) :
    1 ≤ coveringCharge bs s := by
  induction bs generalizing s with
  | nil => exact False.elim hc
  | cons b bs ih =>
    change 1 ≤ Fibre.charge b.δ (b.load s) + b.average s (coveringCharge bs)
    rw [← b.average_hit, ← b.average_add, ← b.average_one s]
    apply b.average_mono_on
    intro z hz
    rcases hc z hz with hh | ht
    · have := coveringCharge_nonneg bs z.1
      simp [flag, hh]; grind
    · have := ih ht
      cases b.hit s z.1 <;> simp [flag] <;> grind

end CoveringSystems
