import FractionalChromatic.GridKernel
import FractionalChromatic.PathRemainder

namespace FractionalChromatic.Kernel

def D (N : Nat) (x r : Rat) := g N (x-r) - g N x + r*gSlope N x

theorem remainder_sum {N : Nat} (x r : Rat) :
    D N x r = sumTo (fun i => remainder x r (knot N i)) N / (N : Rat) := by
  have e (j : Nat) : sumTo (fun i => remainder x r (knot N i)) j =
      sumTo (fun i => term (x-r) (knot N i)) j - sumTo (fun i => term x (knot N i)) j +
      r*sumTo (fun i => slope x (knot N i)) j := by
    induction j with
    | zero => simp [sumTo]; grind
    | succ j ih => simp only [sumTo]; rw [ih]; unfold remainder; grind only
  rw [e]; unfold D g gSlope
  simp only [Rat.div_def]; grind only

private theorem remainder_one (x r : Rat) : remainder x r 1 = 0 := by
  simp [remainder, term, slope, Rat.div_def]; grind

private theorem average_le {N : Nat} (hn : 0 < N) (f g : Nat → Rat)
    (h : ∀ i, 0 < i → i ≤ N → f i ≤ g i) :
    sumTo f N / (N : Rat) ≤ sumTo g N / N := by
  have hp : (0 : Rat) < N := Rat.natCast_lt_natCast.mpr hn
  apply Rat.le_of_mul_le_mul_right (c := (N : Rat)) _ hp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp), Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  exact sumTo_le h

theorem bounds {N : Nat} (hN : 0 < N) {x : Rat} (hx : 0 ≤ x) :
    0 ≤ g N x ∧ g N x ≤ 1 := by
  let f i := term x (knot N i)
  have each (i : Nat) (hi : i ≤ N) : 0 ≤ f i ∧ f i ≤ 1 := by
    obtain ⟨hl,hh⟩ := knot_range hN hi
    let t := knot N i
    by_cases h : t = 1
    · change 0 ≤ term x t ∧ term x t ≤ 1
      rw [h]; simp [term, Rat.div_def]; grind
    · have hp := den_pos_inside hx hl (show t < 1 by grind)
      have eq := Rat.div_mul_cancel (a := 1-t) (Rat.ne_of_gt hp)
      have tx := Rat.mul_nonneg hl hx
      change 0 ≤ term x t ∧ term x t ≤ 1
      constructor
      · apply Rat.le_of_mul_le_mul_right (c := den x t) _ hp
        unfold term; rw [eq, Rat.zero_mul]; grind
      · apply Rat.le_of_mul_le_mul_right (c := den x t) _ hp
        unfold term; rw [eq, Rat.one_mul]; unfold den; grind
  have h₁ := average_le hN (fun _ => 0) f (fun i _ h => (each i h).1)
  have h₂ := average_le hN f (fun _ => 1) (fun i _ h => (each i h).2)
  have hn : (0 : Rat) < N := Rat.natCast_lt_natCast.mpr hN
  have nz := Rat.ne_of_gt hn
  change 0 ≤ sumTo f N / N ∧ sumTo f N / N ≤ 1
  simp only [sumTo_const, Rat.mul_zero, Rat.mul_one, Rat.div_def, Rat.zero_mul,
    Rat.mul_inv_cancel _ nz] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem D_nonneg {N : Nat} (hN : 0 < N) {x r : Rat} (hr : 0 ≤ r) (hx : r ≤ x) :
    0 ≤ D N x r := by
  rw [remainder_sum]
  have h := average_le hN (fun _ => 0) (fun i => remainder x r (knot N i))
    (fun i _ hi => by
      obtain ⟨hl,hu⟩ := knot_range hN hi
      by_cases endpt : knot N i = 1
      · rw [endpt, remainder_one]; exact Rat.le_refl
      · exact remainder_nonneg hr hx hl (by grind))
  simpa only [sumTo_const, Rat.mul_zero, Rat.div_def, Rat.zero_mul] using h

theorem D_superadd {N : Nat} (hN : 0 < N) {x r s : Rat} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : r+s ≤ x) : D N x r + D N x s ≤ D N x (r+s) := by
  let f i := remainder x r (knot N i)
  let g' i := remainder x s (knot N i)
  have H := average_le hN (fun i => 1*f i+1*g' i) (fun i => remainder x (r+s) (knot N i))
    (fun i _ hi => by
      obtain ⟨ha,hb⟩ := knot_range hN hi
      simp only [Rat.one_mul, f, g']
      by_cases e : knot N i = 1
      · simp [e, remainder_one] <;> grind
      · exact remainder_superadd hr hs hx ha (by grind))
  rw [← sumTo_linear] at H
  simp only [Rat.one_mul] at H
  simp only [remainder_sum]
  change sumTo f N / N + sumTo g' N / N ≤ _
  simp only [Rat.div_def] at H ⊢
  rw [← Rat.add_mul]; exact H

theorem D_path {N : Nat} (hN : 0 < N) {a b y d : Rat} (ha : 0 < a) (ha' : a ≤ 1)
    (hy : 0 ≤ y) (hyb : y ≤ b) (hb : b ≤ d) (hb' : b-y ≤ d-1) (hd : 1 ≤ d) :
    a*y^2 * D N d 1 ≤ D N (b/a) (y/a) := by
  let c := a*y^2
  let f i := remainder d 1 (knot N i)
  have H := average_le hN (fun i => c*f i + 0*f i)
    (fun i => remainder (b/a) (y/a) (knot N i)) (fun i _ hi => by
      obtain ⟨ha₀,hb₀⟩ := knot_range hN hi
      simp only [Rat.zero_mul, Rat.add_zero, f, c]
      by_cases e : knot N i = 1
      · simp [e, remainder_one] <;> grind
      · exact path_lower ha ha' hy hyb hb hb' hd ha₀ (by grind))
  rw [← sumTo_linear] at H
  simp only [Rat.zero_mul, Rat.add_zero] at H
  simp only [remainder_sum]
  change c * (sumTo f N / N) ≤ _
  simpa only [Rat.div_def, Rat.mul_assoc] using H

end FractionalChromatic.Kernel
