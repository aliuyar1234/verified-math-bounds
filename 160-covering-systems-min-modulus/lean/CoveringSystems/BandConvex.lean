import CoveringSystems.BandCoupling

namespace CoveringSystems.BandSieve
open DivisorModel HeightAtoms

private theorem walk_append (xs ys : List PrimeStage) (f : Nat → Rat) :
    walk (xs++ys) f=walk xs (walk ys f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,walk,ih]

private theorem walk_sub (bs : List PrimeStage) (f g : Nat → Rat) (h : Nat) :
    walk bs (fun n => f n-g n) h=walk bs f h-walk bs g h := by
  induction bs generalizing h with
  | nil => rfl
  | cons b bs ih => simp only [walk,act,ih,Fibre.mass_sub]

private theorem walk_bound (bs : List PrimeStage) (f g : Nat → Rat) (le : ∀ h,f h≤g h) (i : Nat) :
    walk bs f i≤walk bs g i := by
  induction bs generalizing i with
  | nil => exact le _
  | cons b bs ih => exact mass_mono (law_positive b) (fun e => ih _)

private theorem law_const (b : PrimeStage) (x : Rat) : mass (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun _ => x)=x := by
  have H := mass_mul_right (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun _ => 1) x
  simpa only [Rat.one_mul,Exponent.law_total] using H

private theorem advance_increasing (b : PrimeStage) (f : Nat → Rat) (h : ∀ i j,i≤j → f i≤f j) (i : Nat) :
    f i≤act b f i := by
  rw [← law_const b (f i)]
  exact mass_mono (law_positive b) (fun e => h _ _ (by have := Nat.mul_le_mul_left i (show 1≤e+1 by omega); omega))

def call (t : Rat) (n : Nat) := max 0 ((n:Rat)-t)

theorem call_mono (t : Rat) (x y : Nat) (le : x≤y) : call t x≤call t y := by
  have := Rat.natCast_le_natCast.mpr le; unfold call; grind

theorem call_difference (t : Rat) (d x y : Nat) (hd : 1≤d) (le : x≤y) :
    call t (x*d)-call t x ≤ call t (y*d)-call t y := by
  have xy := Rat.natCast_le_natCast.mpr le
  have d1 := Rat.natCast_le_natCast.mpr hd
  have base : (1:Rat)≤(d:Rat) := d1
  have x0 := Rat.natCast_nonneg (a:=x)
  have y0 := Rat.natCast_nonneg (a:=y)
  have mono := Rat.mul_le_mul_of_nonneg_right xy (Rat.natCast_nonneg (a:=d))
  have gap := Rat.mul_le_mul_of_nonneg_right xy (show 0≤(d:Rat)-1 by grind only)
  have hx := Rat.mul_le_mul_of_nonneg_left base x0
  have hy := Rat.mul_le_mul_of_nonneg_left base y0
  unfold call; simp only [Rat.natCast_mul]; grind

/-- Each additional copy of the same prime law adds at least as much expected
excess as the preceding copy. -/
theorem homogeneous_convex (pre : List PrimeStage) (b : PrimeStage) (t : Rat) (j : Nat) (h : Nat) :
    let F (i : Nat) := walk (pre++List.replicate i b) (call t) h
    F (j+1)-F j ≤ F (j+2)-F (j+1) := by
  let f := call t
  let g (x : Nat) := act b f x-f x
  have eq (x : Nat) : g x=mass (Exponent.law b.u (Fibre.cap b.δ) b.depth)
      (fun e => f (x*(e+1))-f x) := by rw [Fibre.mass_sub,law_const]; rfl
  have hg (x y : Nat) (le : x≤y) : g x≤g y := by
    rw [eq,eq]; exact mass_mono (law_positive b) (fun e => call_difference t _ _ _ (by omega) le)
  have step (i : Nat) : pre++List.replicate (i+1) b=(pre++List.replicate i b)++[b] := by
    rw [List.replicate_succ',List.append_assoc]
  have next (i : Nat) : walk (pre++List.replicate i b) g h=
      walk (pre++List.replicate (i+1) b) f h-walk (pre++List.replicate i b) f h := by
    rw [step,walk_append (pre++List.replicate i b) [b]]; exact walk_sub .. 
  simp only
  change _ ≤ walk (pre++List.replicate (j+2) b) f h-walk (pre++List.replicate (j+1) b) f h
  rw [← next (j+1)]
  change walk (pre++List.replicate (j+1) b) f h-walk (pre++List.replicate j b) f h ≤ _
  rw [← next,step,walk_append (pre++List.replicate j b) [b]]
  exact walk_bound _ _ _ (advance_increasing b g hg) _

/-- Integer-index chord for a sequence with increasing forward differences. -/
theorem rank_chord (f : Nat → Rat) (convex : ∀ j,f (j+1)-f j≤f (j+2)-f (j+1)) {j n : Nat} (le : j≤n) :
    (n:Rat)*f j ≤ ((n-j:Nat):Rat)*f 0+(j:Rat)*f n := by
  let d (i : Nat) := f (i+1)-f i
  have inc (i k : Nat) (ik : i≤k) : d i≤d k := by
    induction ik with
    | refl => exact Rat.le_refl
    | step h ih => exact Rat.le_trans ih (convex _)
  have left (i : Nat) : f i-f 0≤(i:Rat)*d i := by
    induction i with
    | zero => simp [Rat.zero_mul]; grind only
    | succ i ih =>
      have h := Rat.mul_le_mul_of_nonneg_left (inc i (i+1) (by omega)) (Rat.natCast_nonneg (a:=i))
      have c := convex i
      simp only [Rat.natCast_add,Rat.natCast_ofNat]; dsimp only [d] at *; grind only
  have right (k : Nat) : (k:Rat)*d j≤f (j+k)-f j := by
    induction k with
    | zero => simp [Rat.zero_mul]; grind only
    | succ k ih =>
      have h := inc j (j+k) (by omega)
      simp only [Rat.natCast_add,Rat.natCast_ofNat] at *; dsimp only [d] at *; grind only
  have l := Rat.mul_le_mul_of_nonneg_left (left j) (Rat.natCast_nonneg (a:=n-j))
  have r := Rat.mul_le_mul_of_nonneg_left (right (n-j)) (Rat.natCast_nonneg (a:=j))
  rw [Nat.add_sub_of_le le] at r
  have eq := congrArg (fun n : Nat => (n:Rat)) (Nat.sub_add_cancel le)
  rw [Rat.natCast_add] at eq
  rw [← eq]; grind only

end CoveringSystems.BandSieve
