import CoveringSystems.Geometric

namespace CoveringSystems.DivisorModel
open PrimeStage

/-- The expected charge using the independent full-cap kernels. -/
def scalarCost (K : Nat) : (bs : List PrimeStage) → List Nat → Rat
  | [], _ => 0
  | b::bs, ds => Fibre.charge b.δ ((ds.map (fun d => localLoad K d b)).sum) +
      Bellman.kernel (Fibre.cap b.δ) b.u (scalarCost K bs ds)
        (mass (Exponent.positiveLaw b.u b.depth) (fun v => scalarCost K bs (extend b.prime ds v)))

def saving (K : Nat) (bs : List PrimeStage) (ds : List Nat) := scalarCost K bs ds - jointCost K bs ds

theorem weight_nonneg (xs : List α) (w : α → Rat) (h : ∀ a, 0 ≤ w a) : 0 ≤ (xs.map w).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih => exact Rat.add_nonneg (h a) ih

private theorem sublist_sum {xs ys : List α} (hs : xs.Sublist ys) (f : α → Rat) (hf : ∀ a, 0 ≤ f a) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  induction hs with
  | slnil => exact Rat.le_refl
  | cons a _ ih => have h := hf a; simp only [List.map_cons,List.sum_cons]; grind only
  | cons_cons a _ ih => simp only [List.map_cons,List.sum_cons]; grind only

theorem extend_sublist {xs ys : List Nat} (hs : xs.Sublist ys) (p n : Nat) :
    (extend p xs n).Sublist (extend p ys n) := by
  induction n with
  | zero => exact hs
  | succ n ih => exact List.Sublist.append ih (hs.map _)

theorem sublist_extend (ds : List Nat) (p n : Nat) : ds.Sublist (extend p ds n) := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih => exact ih.trans (List.sublist_append_left ..)

theorem load_nonneg (K d : Nat) (b : PrimeStage) : 0 ≤ localLoad K d b :=
  weight_nonneg _ _ (fun _ => Rat.pow_nonneg (Rat.le_of_lt b.u_pos))

theorem hinge_mono {δ x y : Rat} (hδ : δ < 1) (hxy : x ≤ y) :
    Fibre.charge δ x ≤ Fibre.charge δ y := by
  by_cases h : y ≤ δ
  · simp [Fibre.charge,h,show x ≤ δ by grind]
  · have hy := Rat.mul_nonneg (show 0 ≤ y-δ by grind) (Rat.le_of_lt (Fibre.cap_pos hδ))
    have he := Rat.mul_le_mul_of_nonneg_right (show x-δ ≤ y-δ by grind) (Rat.le_of_lt (Fibre.cap_pos hδ))
    simp only [Fibre.charge, ite_eq_right h]; split <;> assumption

theorem scalar_mono (K : Nat) (bs : List PrimeStage) {ds es : List Nat} (hs : ds.Sublist es) :
    scalarCost K bs ds ≤ scalarCost K bs es := by
  induction bs generalizing ds es with
  | nil => exact Rat.le_refl
  | cons b bs ih =>
    have h1 := hinge_mono b.delta_lt (sublist_sum hs _ (fun d => load_nonneg K d b))
    have h2 := mass_mono (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one b.depth)
      (fun v => ih (extend_sublist hs b.prime v))
    have h3 := Bellman.kernel_mono (Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) (Rat.le_of_lt b.u_pos))
      b.cap_bound (ih hs) h2
    simp only [scalarCost]; grind only

private theorem full_increment (K : Nat) (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat) :
    scalarCost K bs ds ≤ mass (Exponent.positiveLaw b.u b.depth) (fun v => scalarCost K bs (extend b.prime ds v)) := by
  have h := mass_mono (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one b.depth)
    (fun v => scalar_mono K bs (sublist_extend ds b.prime v))
  have he := mass_mul_right (Exponent.positiveLaw b.u b.depth) (fun _ => 1) (scalarCost K bs ds)
  rw [Exponent.positiveLaw_total] at he
  simp only [Rat.one_mul] at he
  rwa [he] at h

/-- Exact saving identity for the full divisor recurrence at an arbitrary prime. -/
theorem saving_step (K : Nat) (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat) :
    let load := (ds.map (fun d => localLoad K d b)).sum
    let μ := Exponent.positiveLaw b.u b.depth
    let child := fun v => extend b.prime ds v
    let D0 := saving K bs ds
    let Dplus := mass μ (fun v => saving K bs (child v))
    let B := b.u*(mass μ (fun v => scalarCost K bs (child v)) - scalarCost K bs ds)
    saving K (b::bs) ds = min (Bellman.kernel (Fibre.goodDensity b.δ load) b.u D0 Dplus +
         (Fibre.cap b.δ-Fibre.goodDensity b.δ load)*B)
      (Bellman.kernel (Fibre.cap b.δ) b.u D0 Dplus + Bellman.penalty b.δ load) := by
  dsimp only
  simp only [saving,scalarCost,jointCost,Fibre.mass_sub]
  exact Bellman.difference ..

/-- The joint upper can only reduce the full-cap scalar bound. -/
theorem saving_nonneg (K : Nat) (bs : List PrimeStage) (ds : List Nat) : 0 ≤ saving K bs ds := by
  induction bs generalizing ds with
  | nil => change 0 ≤ (0:Rat)-0; grind
  | cons b bs ih =>
    rw [saving_step]; dsimp only
    let a := (ds.map (fun d => localLoad K d b)).sum
    have ⟨hl, hm, hc⟩ := Fibre.density_bounds (α := a) b.δNonneg b.delta_lt
    have hκ := Rat.mul_nonneg (Rat.le_trans hl hm) (Rat.le_of_lt b.u_pos)
    have hcap := Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) (Rat.le_of_lt b.u_pos)
    have hk := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt b.u_pos)) b.cap_bound
    have hm0 : mass (Exponent.positiveLaw b.u b.depth) (fun _ => 0) = 0 := by
      simpa only [Rat.mul_zero] using mass_mul_right (Exponent.positiveLaw b.u b.depth) (fun _ => 1) 0
    have hpos := mass_mono (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one b.depth)
      (f := fun _ => 0) (g := fun n => saving K bs (extend b.prime ds n)) (fun n => ih _)
    rw [hm0] at hpos
    have h1 := Bellman.kernel_mono hκ hk (ih ds) hpos
    have h2 := Bellman.kernel_mono hcap b.cap_bound (ih ds) hpos
    have hin := full_increment K b bs ds
    have hb := Rat.mul_nonneg (Rat.le_of_lt b.u_pos) ((Rat.le_iff_sub_nonneg ..).mp hin)
    have hv := Rat.mul_nonneg (show 0 ≤ Fibre.cap b.δ-Fibre.goodDensity b.δ a by grind) hb
    have hp : 0 ≤ Bellman.penalty b.δ a := by
      unfold Bellman.penalty Fibre.charge; split
      · have := Rat.mul_nonneg (show 0 ≤ b.δ-a by grind) (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)); grind only
      · grind only
    have hz (x : Rat) : Bellman.kernel x b.u 0 0 = 0 := by unfold Bellman.kernel; grind only
    rw [hz] at h1 h2
    dsimp [a] at *; grind

end CoveringSystems.DivisorModel
