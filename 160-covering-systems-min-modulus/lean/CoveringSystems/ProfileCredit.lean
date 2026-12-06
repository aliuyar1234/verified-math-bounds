import CoveringSystems.RoughPrefix

namespace CoveringSystems.DivisorModel
open PrimeStage

theorem credit_persists (K : Nat) (bs tail : List PrimeStage) (ds : List Nat) :
    saving K bs ds ≤ saving K (bs++tail) ds := by
  have hh := cut_horizon K bs tail ds
  unfold saving; rw [scalar_append]; grind only

private theorem positive_average (b : PrimeStage) (f : Nat → Rat) (h : ∀ v, 0 ≤ f v) :
    0 ≤ mass (Exponent.positiveLaw b.u b.depth) f := by
  have ht := mass_mono (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one b.depth) (f := fun _ => 0) h
  have h0 := mass_mul_right (Exponent.positiveLaw b.u b.depth) (fun _ => 1) 0
  simp only [Rat.mul_zero] at h0; rwa [h0] at ht

theorem positive_increment (K : Nat) (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat) :
    0 ≤ b.u*(mass (Exponent.positiveLaw b.u b.depth) (fun v => scalarCost K bs (extend b.prime ds v)) - scalarCost K bs ds) := by
  have h := positive_average b (fun v => scalarCost K bs (extend b.prime ds v)-scalarCost K bs ds)
    (fun v => (Rat.le_iff_sub_nonneg ..).mp (scalar_mono K bs (sublist_extend ds b.prime v)))
  rw [Fibre.mass_sub] at h
  have ht := mass_mul_right (Exponent.positiveLaw b.u b.depth) (fun _ => 1) (scalarCost K bs ds)
  simp only [Rat.one_mul,Exponent.positiveLaw_total] at ht
  rw [ht] at h; exact Rat.mul_nonneg (Rat.le_of_lt b.u_pos) h

private theorem discounted_zero (b : PrimeStage) (a t w : Rat) (ht : 0 ≤ t) (hw : 0 ≤ w) :
    (1-Fibre.cap b.δ*b.u)*t ≤ Bellman.kernel (Fibre.goodDensity b.δ a) b.u t w ∧
    (1-Fibre.cap b.δ*b.u)*t ≤ Bellman.kernel (Fibre.cap b.δ) b.u t w := by
  have ⟨hl, hm, hc⟩ := Fibre.density_bounds (α := a) b.δNonneg b.delta_lt
  have hu := Rat.le_of_lt b.u_pos
  have hm1 := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right hc hu) ht
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_trans hl hm) hu) hw
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) hu) hw
  unfold Bellman.kernel; constructor <;> grind only

def zeroWeight (b : PrimeStage) := 1-Fibre.cap b.δ*b.u

theorem zero_continuation (K : Nat) (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat) :
    zeroWeight b*saving K bs ds ≤ saving K (b::bs) ds := by
  let a := (ds.map (fun d => localLoad K d b)).sum
  have ht := saving_nonneg K bs ds
  have hw := positive_average b (fun v => saving K bs (extend b.prime ds v)) (fun v => saving_nonneg ..)
  have ⟨h1,h2⟩ := discounted_zero b a _ _ ht hw
  have hc := (Fibre.density_bounds (α := a) b.δNonneg b.delta_lt).2.2
  have h1b := Rat.mul_nonneg (show 0 ≤ Fibre.cap b.δ-Fibre.goodDensity b.δ a by grind only) (positive_increment K b bs ds)
  have h2b : 0 ≤ Bellman.penalty b.δ a := by
    unfold Bellman.penalty Fibre.charge; split
    · have := Rat.mul_nonneg (show 0 ≤ b.δ-a by grind) (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)); grind only
    · grind only
  rw [saving_step]; dsimp only [a,zeroWeight] at *; grind

theorem prefix_zero_continuation (K : Nat) (front bs : List PrimeStage) (ds : List Nat) :
    (front.map zeroWeight).prod*saving K bs ds ≤ saving K (front++bs) ds := by
  induction front with
  | nil => simp [Rat.one_mul]
  | cons b front ih =>
    have h := Rat.mul_le_mul_of_nonneg_left ih (show 0 ≤ zeroWeight b by unfold zeroWeight; have := b.cap_bound; grind only)
    have h1 := zero_continuation K b (front++bs) ds
    simp only [List.map_cons,List.prod_cons,List.cons_append]; grind only

/-- A lower bound on the scalar response and an upper bound on the current load
already give a valid local saving, even if both continuation savings are discarded. -/
theorem local_credit (K : Nat) (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat) {a B : Rat}
    (load : (ds.map (fun d => localLoad K d b)).sum ≤ a) (below : a ≤ b.δ) (pos : 0 ≤ B)
    (future : B ≤ b.u*(mass (Exponent.positiveLaw b.u b.depth) (fun v => scalarCost K bs (extend b.prime ds v))-scalarCost K bs ds)) :
    min ((Fibre.cap b.δ-Fibre.goodDensity b.δ a)*B) ((b.δ-a)*Fibre.cap b.δ) ≤ saving K (b::bs) ds := by
  let A := (ds.map (fun d => localLoad K d b)).sum
  have hw := positive_average b (fun v => saving K bs (extend b.prime ds v)) (fun v => saving_nonneg ..)
  have ht := saving_nonneg K bs ds
  have ⟨h1,h2⟩ := discounted_zero b A _ _ ht hw
  have h0 := Rat.mul_nonneg (show 0 ≤ 1-Fibre.cap b.δ*b.u by have := b.cap_bound; grind only) ht
  have hcap := Rat.le_of_lt (Fibre.cap_pos b.delta_lt)
  have hκ := Fibre.density_mono b.delta_lt load
  have hκ' := (Fibre.density_bounds (α := A) b.δNonneg b.delta_lt).2.2
  have hm := Rat.mul_le_mul_of_nonneg_right (show Fibre.cap b.δ-Fibre.goodDensity b.δ a ≤ Fibre.cap b.δ-Fibre.goodDensity b.δ A by grind only) pos
  have hm' := Rat.mul_le_mul_of_nonneg_left future (show 0 ≤ Fibre.cap b.δ-Fibre.goodDensity b.δ A by grind only)
  have h2b := Rat.mul_le_mul_of_nonneg_right (show b.δ-a ≤ b.δ-A by grind only) hcap
  have he : Bellman.penalty b.δ A=(b.δ-A)*Fibre.cap b.δ := by
    simp only [Bellman.penalty,Fibre.charge]; grind only
  rw [saving_step]; dsimp only [A] at *; grind

end CoveringSystems.DivisorModel
