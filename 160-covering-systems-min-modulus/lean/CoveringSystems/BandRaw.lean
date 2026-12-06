import CoveringSystems.BandConvex
import CoveringSystems.BandGrid

namespace CoveringSystems.BandSieve
open DivisorModel HeightAtoms

private theorem scale_max (x m : Rat) (hm : 0≤m) :
    max 0 (x*m)=max 0 x*m := by
  by_cases hx : 0≤x
  · have := Rat.mul_nonneg hx hm; grind
  · have := Rat.mul_le_mul_of_nonneg_right (show x≤0 by grind) hm; grind

def rate (x a c : Rat) (n : Nat) := max 0 ((n:Rat)*x⁻¹-a)*c

theorem rate_call {x : Rat} (hx : 0<x) (a c : Rat) (n : Nat) :
    rate x a c n=call (a*x) n*(x⁻¹*c) := by
  have inv := Rat.mul_inv_cancel _ (Rat.ne_of_gt hx)
  have he : (n:Rat)*x⁻¹-a=((n:Rat)-a*x)*x⁻¹ := by
    have z := congrArg (a*·) inv; grind only
  unfold rate call; rw [he,scale_max _ _ (Rat.le_of_lt (Rat.inv_pos.mpr hx)),Rat.mul_assoc]

theorem raw_rate (pre : List PrimeStage) {p a : Nat} (hp : 1<p) (ha : a≤5000) :
    StrikeGrid.raw pre p a=value pre (rate ((p-1:Nat):Rat) ((a:Rat)/10000) (10000/((10000-a:Nat):Rat))) := by
  let x := ((p-1:Nat):Rat)
  let d := ((10000-a:Nat):Rat)
  have xp : 0<x := Rat.natCast_pos.mpr (by omega)
  have dp : 0<d := Rat.natCast_pos.mpr (by omega)
  have inv := Rat.mul_inv_cancel _ (Rat.ne_of_gt xp)
  have denpos : 0<d*x := Rat.mul_pos dp xp
  have cancel := Rat.div_mul_cancel (a:=(10000:Rat)) (Rat.ne_of_gt dp)
  have aEq : (a:Rat)/10000*10000=(a:Rat) := Rat.div_mul_cancel (by decide)
  have eq (n : Nat) :
      max 0 (10000*(n:Rat)-((a*(p-1):Nat):Rat))=rate x ((a:Rat)/10000) (10000/d) n*(d*x) := by
    rw [rate_call xp,Rat.natCast_mul]
    change max 0 (10000*(n:Rat)-(a:Rat)*x)=max 0 ((n:Rat)-(a:Rat)/10000*x)*(x⁻¹*(10000/d))*(d*x)
    have hi : x⁻¹*(10000/d)*(d*x)=10000 := by
      calc
        _ = (x*x⁻¹)*((10000/d)*d) := by grind only
        _ = _ := by rw [inv,cancel,Rat.one_mul]
    rw [Rat.mul_assoc,hi,← scale_max _ 10000 (by decide)]
    congr 1; grind only
  unfold StrikeGrid.raw heightHinge value
  rw [Rat.natCast_mul (10000-a) (p-1)]
  change expectation pre (fun ds => max 0 (10000*(ds.length:Rat)-((a*(p-1):Nat):Rat))) [1]/(d*x)=_
  rw [show (fun ds : List Nat => max 0 (10000*(ds.length:Rat)-((a*(p-1):Nat):Rat)))=
        (fun ds => rate x ((a:Rat)/10000) (10000/d) ds.length*(d*x)) from funext (fun ds => eq ds.length),expectation_scale]
  change _*(d*x)/(d*x)=_
  rw [Rat.div_def,Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt denpos),Rat.mul_one]

theorem rate_chord {l x h a c : Rat} (hl : 0<l) (lo : l≤x) (hi : x≤h) (hc : 0≤c) (n : Nat) :
    rate x a c n*(h-l) ≤ rate l a c n*(h-x)+rate h a c n*(x-l) := by
  have xp : 0<x := by grind only
  have hp : 0<h := by grind only
  have li := Rat.mul_inv_cancel _ (Rat.ne_of_gt hl)
  have xi := Rat.mul_inv_cancel _ (Rat.ne_of_gt xp)
  have hi' := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
  have gap := Rat.mul_nonneg (show 0≤x-l by grind only) (show 0≤h-x by grind only)
  have recip : x⁻¹*(h-l) ≤ l⁻¹*(h-x)+h⁻¹*(x-l) := by
    have dn := Rat.mul_pos (Rat.mul_pos hl hp) xp
    apply Rat.le_of_mul_le_mul_right _ dn
    have X : x⁻¹*(h-l)*(l*h*x)=(h-l)*l*h := by
      calc
        _ = (x*x⁻¹)*((h-l)*l*h) := by grind only
        _ = _ := by rw [xi,Rat.one_mul]
    have L : l⁻¹*(h-x)*(l*h*x)=(h-x)*h*x := by
      calc
        _ = (l*l⁻¹)*((h-x)*h*x) := by grind only
        _ = _ := by rw [li,Rat.one_mul]
    have R : h⁻¹*(x-l)*(l*h*x)=(x-l)*l*x := by
      calc
        _ = (h*h⁻¹)*((x-l)*l*x) := by grind only
        _ = _ := by rw [hi',Rat.one_mul]
    have non := Rat.mul_nonneg gap (show 0≤h-l by grind only)
    rw [X,Rat.add_mul,L,R]; grind only
  let N := (n:Rat)
  have H := Rat.mul_le_mul_of_nonneg_left recip (Rat.natCast_nonneg (a:=n))
  have a1 := Rat.mul_le_mul_of_nonneg_right (show N*l⁻¹-a≤max 0 (N*l⁻¹-a) by grind) (show 0≤h-x by grind only)
  have a2 := Rat.mul_le_mul_of_nonneg_right (show N*h⁻¹-a≤max 0 (N*h⁻¹-a) by grind) (show 0≤x-l by grind only)
  have p1 := Rat.mul_nonneg (show 0≤max 0 (N*l⁻¹-a) by grind) (show 0≤h-x by grind only)
  have p2 := Rat.mul_nonneg (show 0≤max 0 (N*h⁻¹-a) by grind) (show 0≤x-l by grind only)
  have T : max 0 (N*x⁻¹-a)*(h-l) ≤ max 0 (N*l⁻¹-a)*(h-x)+max 0 (N*h⁻¹-a)*(x-l) := by
    change N*_≤N*_ at H
    by_cases q : 0≤N*x⁻¹-a
    · rw [show max 0 (N*x⁻¹-a)=N*x⁻¹-a by grind]; grind only
    · rw [show max 0 (N*x⁻¹-a)=0 by grind,Rat.zero_mul]; grind only
  have last := Rat.mul_le_mul_of_nonneg_right T hc
  change max 0 (N*x⁻¹-a)*c*(h-l) ≤ max 0 (N*l⁻¹-a)*c*(h-x)+max 0 (N*h⁻¹-a)*c*(x-l)
  grind only

end CoveringSystems.BandSieve
