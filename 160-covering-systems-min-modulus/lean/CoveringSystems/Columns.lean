import CoveringSystems.LoadEnvelope

namespace CoveringSystems.Columns

/-- The extra columns reached by a positive exponent, leaving the zero column separate. -/
def extra (x : Nat × ι → Rat) : Nat → ι → Rat
  | 0, _ => 0
  | n+1, i => extra x n i + x (n+1,i)

def prefixSum (x : Nat × ι → Rat) (n : Nat) : ι → Rat := shift (fun i => x (0,i)) (extra x n)

private theorem extra_nn {x : Nat × ι → Rat} (hx : Nonneg x) (n : Nat) : Nonneg (extra x n) := by
  intro i
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih => exact Rat.add_nonneg ih (hx _)

private theorem extra_below {x y : Nat × ι → Rat} (h : Below x y) (n : Nat) : Below (extra x n) (extra y n) := by
  intro i
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih => have hh := h (n+1,i); simp only [extra]; grind only

private theorem prefix_nn {x : Nat × ι → Rat} (hx : Nonneg x) (n : Nat) : Nonneg (prefixSum x n) :=
  shift_nonneg (fun _ => hx _) (extra_nn hx n)

private theorem prefix_below {x y : Nat × ι → Rat} (h : Below x y) (n : Nat) : Below (prefixSum x n) (prefixSum y n) := by
  intro i; have hh := h (0,i); have he := extra_below h n i
  unfold prefixSum shift; grind only

private theorem prefix_add {x w : Nat × ι → Rat} (n : Nat) :
    prefixSum (shift x w) n = shift (prefixSum x n) (prefixSum w n) := by
  have add (i : ι) : extra (shift x w) n i = extra x n i + extra w n i := by
    induction n with
    | zero => simp [extra]; grind
    | succ n ih => simp only [extra, shift, ih]; grind only
  funext i; simp only [prefixSum, shift, add]; grind only

private theorem prefix_dc {F : (ι → Rat) → Rat} (hf : IncreasingDifferences F) (n : Nat) :
    IncreasingDifferences (fun x => F (prefixSum x n)) where
  mono hx hxy := hf.mono (prefix_nn hx n) (prefix_below hxy n)
  gain hx hxy hw := by simp only [prefix_add]; exact hf.gain (prefix_nn hx n) (prefix_below hxy n) (prefix_nn hw n)

private theorem prefix_increment {F : (ι → Rat) → Rat} (hf : IncreasingDifferences F)
    {x y : Nat × ι → Rat} (hx : Nonneg x) (hxy : Below x y) (n : Nat) :
    F (prefixSum x n)-F (fun i => x (0,i)) ≤ F (prefixSum y n)-F (fun i => y (0,i)) := by
  have hgain := hf.gain (x := fun i => x (0,i)) (y := fun i => y (0,i)) (w := extra x n)
    (fun i => hx _) (fun i => hxy _) (extra_nn hx n)
  have hcmp : Below (shift (fun i => y (0,i)) (extra x n)) (prefixSum y n) := by
    intro i; have hh := extra_below hxy n i; unfold prefixSum shift; grind only
  have hm := hf.mono (shift_nonneg (fun i => Rat.le_trans (hx (0,i)) (hxy (0,i))) (extra_nn hx n)) hcmp
  unfold prefixSum at *; grind only

private theorem mean_dc {f : α → (ι → Rat) → Rat} {μ : List (α × Rat)} (hp : Positive μ)
    (hf : ∀ a, IncreasingDifferences (f a)) : IncreasingDifferences (fun x => mass μ (fun a => f a x)) where
  mono hx hxy := mass_mono hp (fun a => (hf a).mono hx hxy)
  gain {x y w} hx hxy hw := by
    rw [← Fibre.mass_sub, ← Fibre.mass_sub]
    exact mass_mono hp (fun a => (hf a).gain hx hxy hw)

private theorem mean_const {μ : List (α × Rat)} (h : mass μ (fun _ => 1) = 1) (k : Rat) :
    mass μ (fun _ => k) = k := by
  have hh := mass_mul_right μ (fun _ => 1) k
  simpa [h] using hh

/-- A single reverse step. The positive-exponent law may be any finite probability law. -/
theorem prime_step_dc {δ u : Rat} (hδ : 0 ≤ δ) (hd : δ < 1) (hu : 0 ≤ u) (hu' : Fibre.cap δ*u ≤ 1)
    {F : (ι → Rat) → Rat} (hf : IncreasingDifferences F) (μ : List (Nat × Rat)) (hp : Positive μ)
    (huμ : mass μ (fun _ => 1) = 1) :
    IncreasingDifferences (Bellman.liftJoint δ u (fun x => F (fun i => x (0,i)))
      (fun x => mass μ (fun v => F (prefixSum x v)))) := by
  have h0 : IncreasingDifferences (fun x : Nat × ι → Rat => F (fun i => x (0,i))) :=
    ⟨fun hx hxy => hf.mono (fun _ => hx _) (fun _ => hxy _),
     fun hx hxy hw => hf.gain (fun _ => hx _) (fun _ => hxy _) (fun _ => hw _)⟩
  apply Bellman.joint_increasingDifferences hδ hd hu hu' h0 (mean_dc hp (prefix_dc hf))
  · intro x hx
    rw [← mean_const huμ (F (fun i => x (0,i)))]
    apply mass_mono hp
    intro v
    exact hf.mono (fun i => hx _) (below_shift (extra_nn hx v))
  · intro x y hx hxy
    rw [← mean_const huμ (F (fun i => x (0,i))), ← mean_const huμ (F (fun i => y (0,i))),
      ← Fibre.mass_sub, ← Fibre.mass_sub]
    exact mass_mono hp (prefix_increment hf hx hxy)

end CoveringSystems.Columns
