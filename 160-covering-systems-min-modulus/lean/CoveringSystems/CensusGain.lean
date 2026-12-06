import CoveringSystems.FixedLaw
import CoveringSystems.StrikePrice

namespace CoveringSystems.Census
open Rough DivisorModel

/-- A core height t, a rough multiplier h, and d=p*D₁+D₂
give the integer clipped exclusion numerator. -/
def gain (p a t d h : Nat) :=
  min ((p-1)*d*δScale) ((δScale*t*h-a*(p-1))*p^2)

theorem gain_le_clipped {p a t d h : Nat} {xs : List Nat}
    (height : t*h ≤ xs.length)
    (miss : (p-1)*d ≤ excluded p xs) :
    gain p a t d h ≤ clipped p a xs := by
  have E := Nat.mul_le_mul_left δScale miss
  have H := Nat.mul_le_mul_right (p^2) (Nat.sub_le_sub_right (Nat.mul_le_mul_left δScale height) (a*(p-1)))
  have he (n : Nat) : (δScale*n-a*(p-1))*p^2=hinge p a (n*p^2) := by
    unfold hinge den
    rw [Nat.sub_mul (δScale*n) (a*(p-1)) (p^2)]
    simp only [Nat.mul_assoc]
  rw [he,he] at H
  have hr : (δScale*t*h-a*(p-1))*p^2=hinge p a (t*h*p^2) := by simpa only [Nat.mul_assoc δScale t h] using he (t*h)
  unfold gain clipped; rw [hr]
  have e : (p-1)*d*δScale ≤ δScale*excluded p xs := by simpa only [Nat.mul_comm δScale] using E
  omega

/-- A table row lists the multiplier h and its lower mass. -/
abbrev Atom := Nat × Nat

def weight (xs : List Atom) := (xs.map Prod.snd).sum
def moment (xs : List Atom) := (xs.map (fun x => x.1*x.2)).sum
def integral (p a t d : Nat) (xs : List Atom) :=
  (xs.map (fun x => gain p a t d x.1*x.2)).sum

def low (p a t h : Nat) := δScale*t*h ≤ a*(p-1)
def middle (p a t d h : Nat) := δScale*t*h*p^2 ≤ a*(p-1)*p^2+(p-1)*d*δScale

private theorem scale_sub {x y : Nat} (h : y ≤ x) (m : Nat) : (x-y)*m+y*m=x*m := by
  rw [← Nat.add_mul,Nat.sub_add_cancel h]

private theorem integral_mid (p a t d : Nat) (xs : List Atom)
    (lo : ∀ x ∈ xs, ¬ low p a t x.1) (hi : ∀ x ∈ xs, middle p a t d x.1) :
    integral p a t d xs + a*(p-1)*weight xs*p^2 = δScale*t*moment xs*p^2 := by
  induction xs with
  | nil => simp [integral,weight,moment]
  | cons x xs ih =>
    have H := ih (fun z hz => lo z (by simp [hz])) (fun z hz => hi z (by simp [hz]))
    have hl := lo x (by simp)
    have hh := hi x (by simp)
    unfold low at hl; unfold middle at hh
    have hz := scale_sub (Nat.le_of_lt (Nat.lt_of_not_ge hl)) (p^2)
    have eq : gain p a t d x.1=(δScale*t*x.1-a*(p-1))*p^2 := by unfold gain; omega
    have hm := congrArg (·*x.2) hz
    simp only [integral,weight,moment,List.map_cons,List.sum_cons,eq] at H ⊢
    grind only

private theorem integral_hi (p a t d : Nat) (xs : List Atom)
    (hi : ∀ x ∈ xs, ¬ middle p a t d x.1) :
    integral p a t d xs=(p-1)*d*δScale*weight xs := by
  induction xs with
  | nil => simp [integral,weight]
  | cons x xs ih =>
    have H := ih (fun z hz => hi z (by simp [hz]))
    have hh := hi x (by simp)
    unfold middle at hh
    have hsub : a*(p-1) ≤ δScale*t*x.1 := by
      by_cases he : a*(p-1) ≤ δScale*t*x.1
      · exact he
      · have := Nat.mul_le_mul_right (p^2) (Nat.le_of_not_ge he); omega
    have hz := scale_sub hsub (p^2)
    have eq : gain p a t d x.1=(p-1)*d*δScale := by unfold gain; omega
    simp only [integral,weight,List.map_cons,List.sum_cons,eq] at H ⊢; grind only

private theorem integral_lo (p a t d : Nat) (xs : List Atom)
    (lo : ∀ x ∈ xs, low p a t x.1) : integral p a t d xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hz := Nat.sub_eq_zero_of_le (lo x (by simp))
    have hr := ih (fun q hq => lo q (by simp [hq]))
    simp only [integral,List.map_cons,List.sum_cons,gain,hz,Nat.zero_mul,Nat.min_zero,Nat.zero_add] at hr ⊢
    exact hr

private theorem integral_append (p a t d : Nat) (xs ys : List Atom) :
    integral p a t d (xs++ys)=integral p a t d xs+integral p a t d ys := by
  simp [integral,List.sum_append]

/-- The two divisions in a census row round down independently. This covers
both one-dimensional heights and rows grouped by the number of extra divisors. -/
def rowCredit (p a t d : Nat) (mid high : List Atom) : Nat :=
  (δScale*t*moment mid - a*(p-1)*weight mid)/((p-1)*(δScale-a)) +
  weight high*d*δScale/(p^2*(δScale-a))

theorem rowCredit_sound {p a t d : Nat} (hp : 1<p) (xs ys zs : List Atom)
    (zero : ∀ x ∈ xs, low p a t x.1)
    (above : ∀ y ∈ ys, ¬ low p a t y.1) (below : ∀ y ∈ ys, middle p a t d y.1)
    (top : ∀ z ∈ zs, ¬ middle p a t d z.1) :
    rowCredit p a t d ys zs*(den p*(δScale-a)) ≤ integral p a t d (xs++ys++zs) := by
  rw [integral_append,integral_append,integral_lo _ _ _ _ xs zero,Nat.zero_add,integral_hi _ _ _ _ zs top]
  let l := δScale*t*moment ys
  let r := a*(p-1)*weight ys
  let u := (p-1)*(δScale-a)
  let v := p^2*(δScale-a)
  have he := integral_mid p a t d ys above below
  change integral p a t d ys+r*p^2=l*p^2 at he
  have hpos : 0 < p^2 := Nat.pow_pos (by omega)
  have hr : r ≤ l := Nat.le_of_mul_le_mul_right (by omega : r*p^2 ≤ l*p^2) hpos
  have hsub := scale_sub hr (p^2)
  have L := Nat.mul_le_mul_right (p^2) (Nat.div_mul_le_self (l-r) u)
  have R := Nat.mul_le_mul_right (p-1) (Nat.div_mul_le_self (weight zs*d*δScale) v)
  have hU : den p*(δScale-a)=u*p^2 := by unfold den u; ac_rfl
  have hV : den p*(δScale-a)=v*(p-1) := by unfold den v; ac_rfl
  change ((l-r)/u+(weight zs*d*δScale)/v)*(den p*(δScale-a)) ≤ _
  rw [Nat.add_mul]
  calc
    _ = (l-r)/u*u*p^2 + (weight zs*d*δScale)/v*v*(p-1) := by
      rw [Nat.mul_assoc ((l-r)/u),Nat.mul_assoc ((weight zs*d*δScale)/v),← hU,← hV]
    _ ≤ (l-r)*p^2+(weight zs*d*δScale)*(p-1) := Nat.add_le_add L R
    _ = _ := by grind only

end CoveringSystems.Census
