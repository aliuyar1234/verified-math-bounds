import CoveringSystems.Scalar

namespace CoveringSystems.DivisorModel
open PrimeStage

/-- The undiscounted expectation of an arbitrary terminal payment on the full-cap model. -/
def expectation : List PrimeStage → (List Nat → Rat) → List Nat → Rat
  | [], f, ds => f ds
  | b::bs, f, ds => Bellman.kernel (Fibre.cap b.δ) b.u (expectation bs f ds)
      (mass (Exponent.positiveLaw b.u b.depth) (fun v => expectation bs f (extend b.prime ds v)))

private theorem expect_mono {f g : List Nat → Rat} (h : ∀ ds, f ds ≤ g ds) (bs : List PrimeStage) (ds : List Nat) :
    expectation bs f ds ≤ expectation bs g ds := by
  induction bs generalizing ds with
  | nil => exact h ds
  | cons b bs ih =>
    apply Bellman.kernel_mono (Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) (Rat.le_of_lt b.u_pos)) b.cap_bound (ih _)
    exact mass_mono (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one _) (fun _ => ih _)

private theorem expect_growth {f : List Nat → Rat} (h : ∀ {ds es}, ds.Sublist es → f ds ≤ f es)
    (bs : List PrimeStage) {ds es : List Nat} (hs : ds.Sublist es) : expectation bs f ds ≤ expectation bs f es := by
  induction bs generalizing ds es with
  | nil => exact h hs
  | cons b bs ih =>
    apply Bellman.kernel_mono (Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) (Rat.le_of_lt b.u_pos)) b.cap_bound (ih hs)
    exact mass_mono (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one _)
      (fun v => ih (extend_sublist hs b.prime v))

private theorem full_avg_lower {μ : List (α × Rat)} (hp : Positive μ) (h1 : mass μ (fun _ => 1)=1)
    {f : α → Rat} {x : Rat} (h : ∀ v, x ≤ f v) : x ≤ mass μ f := by
  have hm := mass_mono hp h
  have he := mass_mul_right μ (fun _ => 1) x
  rw [h1] at he; simp only [Rat.one_mul] at he
  rwa [he] at hm

private theorem with_terminal {δ a u x y r s X Y : Rat} (hδ : 0 ≤ δ) (hd : δ < 1)
    (hu : 0 ≤ u) (hcap : Fibre.cap δ*u ≤ 1) (hx : X ≤ x+r) (hy : Y ≤ y+s) (hrs : r ≤ s) :
    Bellman.joint δ a u X Y ≤ Bellman.joint δ a u x y + Bellman.kernel (Fibre.cap δ) u r s := by
  have ⟨hl, hm, hc⟩ := Fibre.density_bounds (α := a) hδ hd
  have hκ := Rat.mul_nonneg (Rat.le_trans hl hm) hu
  have hle := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hc hu) hcap
  have hfull := Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos hd)) hu
  have h1 := Bellman.kernel_mono hκ hle hx hy
  have h2 := Bellman.kernel_mono hfull hcap hx hy
  have h3 := Rat.mul_nonneg (show 0 ≤ Fibre.cap δ-Fibre.goodDensity δ a by grind)
    (Rat.mul_nonneg hu (show 0 ≤ s-r by grind))
  unfold Bellman.joint Bellman.kernel at *; grind

/-- The cost of an arbitrary suffix can be reserved under the independent full-cap
prefix law. This allows a fixed finite certificate to serve all larger horizons. -/
theorem cut_horizon (K : Nat) (bs tail : List PrimeStage) (ds : List Nat) :
    jointCost K (bs++tail) ds ≤ jointCost K bs ds + expectation bs (scalarCost K tail) ds := by
  induction bs generalizing ds with
  | nil =>
    have h := saving_nonneg K tail ds
    change jointCost K tail ds ≤ 0+scalarCost K tail ds
    unfold saving at h; grind only
  | cons b bs ih =>
    let μ := Exponent.positiveLaw b.u b.depth
    let child := extend b.prime ds
    have H := mass_mono (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one b.depth)
      (fun v => ih (child v))
    rw [mass_add] at H
    have hr := full_avg_lower (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one b.depth)
      (Exponent.positiveLaw_total ..) (fun v => expect_growth (scalar_mono K tail) bs (sublist_extend ds b.prime v))
    exact with_terminal b.δNonneg b.delta_lt (Rat.le_of_lt b.u_pos) b.cap_bound (ih ds) H hr

end CoveringSystems.DivisorModel
