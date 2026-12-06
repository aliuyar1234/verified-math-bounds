import CoveringSystems.PrefixBank
import CoveringSystems.StrikePrice

namespace CoveringSystems.HeightAtoms
open DivisorModel PrimeStage

def part (base : PrefixBank) (h w cuts : Nat → Nat) (num i : Nat) :=
  w i*minimumAt base num (10000*h i) (cuts i)/FixedLaw.scale

def deduction (base : PrefixBank) (g : Geometry) (w cuts : Nat → Nat) (num : Nat) :=
  ((List.range g.size).map (part base g.height w cuts num)).sum

def checkCuts (base : PrefixBank) (g : Geometry) (w cuts : Nat → Nat) (num : Nat) :=
  (List.range g.size).all fun i => w i==0 || cutOK base num (10000*g.height i) (cuts i)

private theorem sumCast (is : List Nat) (f : Nat → Nat) :
    (((is.map f).sum : Nat) : Rat)=(is.map (fun i => (f i : Rat))).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]

theorem deduction_sound (base : PrefixBank) {pre suff : List PrimeStage} (valid : BaseValid base pre)
    (g : Geometry) (w cuts : Nat → Nat) (num : Nat) (later : Good g w suff)
    (distinct : ((List.range g.size).map g.height).Nodup) (pos : ∀ i, i<g.size → 0<g.height i)
    (checks : checkCuts base g w cuts num=true) :
    (deduction base g w cuts num : Rat) ≤ (FixedLaw.scale : Rat)*
      value (pre++suff) (fun n => min (n : Rat) ((num : Rat)/10000)) := by
  have hn : 0 ≤ (num : Rat)/10000 := Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel : (0 : Rat)≤(10000 : Rat)⁻¹)
  have total := minimum_projection pre suff hn (List.range g.size) g.height w distinct
    (fun i hi => later i (List.mem_range.mp hi))
  refine Rat.le_trans ?_ total
  unfold deduction; rw [sumCast]
  apply FixedLaw.sum_bound
  intro i hi
  have check := List.all_eq_true.mp checks i hi
  rcases Bool.or_eq_true_iff.mp check with zero|ok
  · have zz := beq_iff_eq.mp zero; simp [part,zz,Rat.zero_mul]
  · have hd := pos i (List.mem_range.mp hi)
    have bound := minimumAt_sound base pre valid num (10000*g.height i) (cuts i)
      (Nat.mul_pos (by decide) hd) ok
    have eq : (num : Rat)/((10000*g.height i : Nat) : Rat)=(num : Rat)/10000/(g.height i : Rat) := by
      simp only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.div_def,Rat.inv_mul_rev]; grind only
    rw [eq] at bound
    have step := Rat.mul_le_mul_of_nonneg_left bound (Rat.natCast_nonneg (a:=w i))
    apply FixedLaw.floor_bound (by decide : 0<FixedLaw.scale)
    rw [Rat.natCast_mul]; grind only

private theorem scaleHinge (bs : List PrimeStage) (num : Nat) :
    heightHinge bs 10000 (num : Rat)=heightHinge bs 1 ((num : Rat)/10000)*10000 := by
  unfold heightHinge
  rw [← expectation_scale]
  congr 1; funext ds
  have id (x y : Rat) : max 0 (10000*x-y)=max 0 (1*x-y/10000)*10000 := by grind
  exact id _ _

def quote (mean sub p a : Nat) :=
  StrikeGrid.ceilQuot ((mean-sub)*10000) ((10000-a)*(p-1))

theorem quote_sound {bs : List PrimeStage} {p a M sub : Nat} (hp : 1<p) (ha : a≤5000)
    (mean : value bs (fun n => (n : Rat))*(FixedLaw.scale : Rat) ≤ (M : Rat))
    (deduct : (sub : Rat) ≤ (FixedLaw.scale : Rat)*
      value bs (fun n => min (n : Rat) (((a*(p-1) : Nat) : Rat)/10000))) :
    StrikeGrid.raw bs p a*(FixedLaw.scale : Rat) ≤ (quote M sub p a : Rat) := by
  let den := (10000-a)*(p-1)
  have dpos : 0<den := Nat.mul_pos (by omega) (by omega)
  have H := hinge_from_minimum bs mean deduct
  have su := Rat.natCast_le_natCast.mpr (show M≤(M-sub)+sub by omega)
  rw [Rat.natCast_add] at su
  apply StrikeGrid.roundUp dpos
  unfold StrikeGrid.raw; rw [scaleHinge,Rat.natCast_mul (M-sub)]
  have he (v s : Rat) : (v*10000/(den : Rat))*s*(den : Rat)=v*s*10000 := by
    calc
      _ = (v*10000/(den : Rat)*(den : Rat))*s := by grind only
      _ = _ := by rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr dpos))]; grind only
  rw [he]; grind only

end CoveringSystems.HeightAtoms
