import CoveringSystems.BandMultiplicity
import CoveringSystems.ScalarProjection

namespace CoveringSystems.BandSieve
open DivisorModel PrimeStage

abbrev Law := List (Nat × Rat)

def average : List Law → (List Nat → Rat) → Rat
  | [],f => f []
  | law::laws,f => mass law (fun d => average laws (fun ds => f (d::ds)))

def sizeLaw (b : PrimeStage) : Law :=
  (Exponent.law b.u (Fibre.cap b.δ) b.depth).map (fun (e,w) => (e+1,((e+1 : Nat) : Rat)*w))

theorem sizeLaw_mean (b : PrimeStage) (f : Nat → Rat) :
    mass (sizeLaw b) f=mass (Exponent.law b.u (Fibre.cap b.δ) b.depth)
      (fun e => ((e+1 : Nat) : Rat)*f (e+1)) := by
  unfold sizeLaw
  generalize Exponent.law b.u (Fibre.cap b.δ) b.depth=xs
  induction xs with
  | nil => rfl
  | cons z xs ih => simp only [List.map_cons,mass,ih]; grind only

theorem sizeLaw_positive (b : PrimeStage) : Positive (sizeLaw b) := by
  intro z hz
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp hz
  exact Rat.mul_nonneg Rat.natCast_nonneg (law_positive b x h)

theorem avg_add (laws : List Law) (f g : List Nat → Rat) :
    average laws (fun xs => f xs+g xs)=average laws f+average laws g := by
  induction laws generalizing f g with
  | nil => rfl
  | cons m ms ih =>
    rw [average,average,average,← mass_add]
    apply mass_congr; intro d
    exact ih (fun xs => f (d::xs)) (fun xs => g (d::xs))

theorem avg_scale (laws : List Law) (f : List Nat → Rat) (s : Rat) :
    average laws (fun xs => f xs*s)=average laws f*s := by
  induction laws generalizing f with
  | nil => rfl
  | cons m ms ih => simp only [average,ih,mass_mul_right]

theorem avg_mono (laws : List Law) (pos : ∀ m∈laws, Positive m) (f g : List Nat → Rat)
    (bound : ∀ xs, f xs≤g xs) : average laws f≤average laws g := by
  induction laws generalizing f g with
  | nil => exact bound []
  | cons m ms ih =>
    apply mass_mono (pos m (by simp))
    exact fun d => ih (fun m h => pos m (by simp [h])) _ _ (fun ds => bound (d::ds))

theorem weighted_expectation (bs : List PrimeStage) (f : Nat → Rat) (ds : List Nat) :
    expectation bs (fun xs => (xs.length : Rat)*f xs.length) ds =
    (ds.length : Rat)*average (bs.map sizeLaw) (fun vs => f (ds.length*vs.prod)) := by
  induction bs generalizing ds with
  | nil => simp [expectation,average]
  | cons b bs ih =>
    rw [expectation_step,List.map_cons,average,sizeLaw_mean]
    rw [Rat.mul_comm (ds.length : Rat),← mass_mul_right]
    apply mass_congr
    intro e
    rw [ih,length_extend,Rat.natCast_mul]
    simp only [List.prod_cons,Nat.mul_assoc]
    grind only

theorem band_hinge (pre bs : List PrimeStage) {t : Rat} (ht : 0≤t) :
    heightHinge (pre++bs) 1 t=average (bs.map sizeLaw) (fun vs =>
      heightHinge pre 1 (t/(vs.prod : Rat))) := by
  change HeightAtoms.value (pre++bs) (fun n => max 0 (1*(n : Rat)-t))=_
  rw [HeightAtoms.convolution]
  let f (d : Nat) := heightHinge pre 1 (t/(d : Rat))
  have eq (d : Nat) :
      HeightAtoms.value pre (fun n => max 0 (1*((n*d : Nat) : Rat)-t))=(d : Rat)*f d := by
    unfold HeightAtoms.value f heightHinge
    rw [Rat.mul_comm (d : Rat),← expectation_scale]
    congr 1; funext xs
    change max 0 (1*((xs.length*d : Nat) : Rat)-t)=max 0 (1*(xs.length : Rat)-t/(d : Rat))*(d : Rat)
    rw [Rat.natCast_mul]
    by_cases hz : d=0
    · simp [hz,Rat.mul_zero]; grind
    · have hp := Rat.natCast_pos.mpr (by omega : 0<d)
      have hd := Rat.div_mul_cancel (a:=t) (Rat.ne_of_gt hp)
      have bd : (xs.length : Rat)*(d : Rat)-t=((xs.length : Rat)-t/(d : Rat))*(d : Rat) := by
        grind only
      simp only [Rat.one_mul,bd]
      by_cases hl : 0≤(xs.length : Rat)-t/(d : Rat)
      · have := Rat.mul_nonneg hl (Rat.le_of_lt hp); grind
      · have := Rat.mul_le_mul_of_nonneg_right (show (xs.length : Rat)-t/(d : Rat)≤0 by grind) (Rat.le_of_lt hp); grind
  rw [funext eq]
  unfold HeightAtoms.value; rw [weighted_expectation]
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Rat.natCast_ofNat,Rat.one_mul,Nat.one_mul]
  rfl

end CoveringSystems.BandSieve
