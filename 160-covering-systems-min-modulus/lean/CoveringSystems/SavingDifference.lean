import CoveringSystems.SavingSources
import CoveringSystems.LinearLaw

namespace CoveringSystems.SavingLedger
open DivisorModel PrimeStage

def SameDivisors (xs ys : List Nat) := ∀ f : Nat → Rat,linearValue f xs=linearValue f ys

private theorem series_add (f g : Nat → Rat) (n : Nat) :
    series (fun i => f i+g i) n=series f n+series g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [series,ih]; grind only

private theorem series_swap (f : Nat → Nat → Rat) (n m : Nat) :
    series (fun i => series (f i) m) n=series (fun j => series (fun i => f i j) n) m := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [series,ih,series_add]

theorem same_extend {xs ys} (same : SameDivisors xs ys) (p e : Nat) :
    SameDivisors (extend p xs e) (extend p ys e) := by
  intro f; rw [extended_linear,extended_linear]; exact same _

theorem swap_extend (ds : List Nat) (p e q v : Nat) :
    SameDivisors (extend p (extend q ds v) e) (extend q (extend p ds e) v) := by
  intro f
  simp only [extended_linear]
  congr 1; funext d
  rw [series_swap]
  congr 1; funext i; congr 1; funext j
  congr 1; ac_rfl

theorem scalar_same {xs ys} (same : SameDivisors xs ys) (K : Nat) (bs : List PrimeStage) :
    scalarCost K bs xs=scalarCost K bs ys := by
  induction bs generalizing xs ys with
  | nil => rfl
  | cons b bs ih =>
    change Fibre.charge b.δ (linearValue _ xs)+_=Fibre.charge b.δ (linearValue _ ys)+_
    rw [same,ih same]
    congr 2; exact mass_congr _ (fun e => ih (same_extend same b.prime e))

def delta (K r j : Nat) (bs : List PrimeStage) (ds : List Nat) :=
  scalarCost K bs (extend r ds (j+1))-scalarCost K bs (extend r ds j)

theorem delta_nonneg (K r j : Nat) (bs : List PrimeStage) (ds : List Nat) : 0≤delta K r j bs ds :=
  (Rat.le_iff_sub_nonneg ..).mp (scalar_mono K bs (List.sublist_append_left ..))

def chargeDelta (K r j : Nat) (b : PrimeStage) (ds : List Nat) :=
  Fibre.charge b.δ (linearValue (fun d => localLoad K d b) (extend r ds (j+1)))-
  Fibre.charge b.δ (linearValue (fun d => localLoad K d b) (extend r ds j))

private theorem scalar_law (K : Nat) (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat) :
    scalarCost K (b::bs) ds=Fibre.charge b.δ (linearValue (fun d => localLoad K d b) ds)+
      mass (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun e => scalarCost K bs (extend b.prime ds e)) := by
  rw [Exponent.law_mean]; rfl

theorem delta_step (K r j : Nat) (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat) :
    delta K r j (b::bs) ds=chargeDelta K r j b ds+
      mass (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun e => delta K r j bs (extend b.prime ds e)) := by
  unfold delta chargeDelta
  rw [scalar_law,scalar_law,Fibre.mass_sub]
  have F (i : Nat) : (fun e => scalarCost K bs (extend b.prime (extend r ds i) e))=
      (fun e => scalarCost K bs (extend r (extend b.prime ds e) i)) :=
    funext (fun e => scalar_same (swap_extend ds b.prime e r i) K bs)
  rw [F,F]; grind only

theorem delta_row (K r j : Nat) (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat)
    {a k scale source : Nat} (cap : a≤5000) (rate : b.δ=(a:Rat)/10000) (depth : k≤b.depth+1)
    (localBound : (source:Rat)≤(scale:Rat)*chargeDelta K r j b ds)
    (row : Nat → Nat)
    (points : ∀ e,e<k → (row e:Rat)≤(scale:Rat)*delta K r j bs (extend b.prime ds e)) :
    ((source+FixedLaw.lower b.prime a k row:Nat):Rat)≤(scale:Rat)*delta K r j (b::bs) ds := by
  have P := FixedLaw.lower_sound b cap rate depth row _ (fun e =>
    Rat.mul_nonneg (Rat.natCast_nonneg (a:=scale)) (delta_nonneg K r j bs (extend b.prime ds e))) points
  have eq (e : Nat) : (scale:Rat)*delta K r j bs (extend b.prime ds e)=delta K r j bs (extend b.prime ds e)*(scale:Rat) := Rat.mul_comm ..
  rw [funext eq,mass_mul_right] at P
  rw [delta_step,Rat.natCast_add]; grind only

private theorem linear_append (f : Nat → Rat) (xs ys : List Nat) :
    linearValue f (xs++ys)=linearValue f xs+linearValue f ys := by
  simp only [linearValue,List.map_append,List.sum_append]

theorem hinge_increment (δ x y : Rat) (non : 0≤y) :
    Fibre.charge δ (x+y)-Fibre.charge δ x=Fibre.cap δ*min y (max 0 (x+y-δ)) := by
  by_cases a : x+y≤δ
  · have b : x≤δ := by grind only
    rw [Fibre.charge,ite_eq_left a,Fibre.charge,ite_eq_left b,
      show max 0 (x+y-δ)=0 by grind, show min y 0=0 by grind]; grind only
  · have pos : max 0 (x+y-δ)=x+y-δ := by grind
    rw [Fibre.charge,ite_eq_right a,pos]
    by_cases b : x≤δ
    · rw [Fibre.charge,ite_eq_left b,show min y (x+y-δ)=x+y-δ by grind]; grind only
    · rw [Fibre.charge,ite_eq_right b,show min y (x+y-δ)=y by grind]; grind only

theorem charge_delta_lower (K r j : Nat) (b : PrimeStage) (ds : List Nat) (old add : Rat)
    (base : old≤linearValue (fun d => localLoad K d b) (extend r ds j))
    (column : add≤linearValue (fun d => localLoad K d b) (ds.map (·*r^(j+1)))) :
    Fibre.cap b.δ*min add (max 0 (old+add-b.δ))≤chargeDelta K r j b ds := by
  let f := fun d => localLoad K d b
  let v := ds.map (·*r^(j+1))
  have pos : 0≤linearValue f v := weight_nonneg _ _ (fun _ => load_nonneg ..)
  change _ ≤ Fibre.charge b.δ (linearValue f (extend r ds j++v))-Fibre.charge b.δ (linearValue f (extend r ds j))
  rw [linear_append,hinge_increment _ _ _ pos]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt (Fibre.cap_pos b.delta_lt))
  change add≤linearValue f v at column; change old≤linearValue f (extend r ds j) at base
  grind

end CoveringSystems.SavingLedger
