import CoveringSystems.SavingMarginal

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel PrimeStage Census.Summary BandSieve

abbrev W : Nat := 2^44

def word (p h f s : Nat) := if h≤2^70 then W*(h*p^2-missing p f s)/Rough.den p-1 else 0

private theorem power_le {x y : Rat} (non : 0≤x) (le : x≤y) (n : Nat) : x^n≤y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    have l := Rat.mul_le_mul_of_nonneg_right ih non
    have u := Rat.mul_le_mul_of_nonneg_left le (Rat.pow_nonneg (Rat.le_trans non le) (n:=n)); grind only

private theorem depth_error {p h : Nat} (rough : 29≤p) (bound : h≤2^70) :
    (W:Rat)*(h:Rat)*((p:Rat)⁻¹^60*((p:Rat)-1)⁻¹)≤1 := by
  have p29 := Rat.natCast_le_natCast.mpr rough
  have p1 : (1:Rat)≤(p:Rat)-1 := by grind only
  have gap := inv_order (by decide : (0:Rat)<1) p1
  have l := inv_order (by decide : (0:Rat)<29) p29
  have ppos : 0<(p:Rat) := Rat.natCast_pos.mpr (by omega)
  have P := power_le (Rat.le_of_lt (Rat.inv_pos.mpr ppos)) l 60
  have pos := Rat.pow_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr ppos)) (n:=60)
  have H := Rat.mul_le_mul_of_nonneg_left gap pos
  rw [show (1:Rat)⁻¹=1 by decide +kernel,Rat.mul_one] at H
  have factor := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans H P) (Rat.mul_nonneg (Rat.natCast_nonneg (a:=W)) (Rat.natCast_nonneg (a:=h)))
  have h2 := Rat.natCast_le_natCast.mpr bound
  have add := Rat.mul_le_mul_of_nonneg_right h2 (by decide +kernel : 0≤(W:Rat)*(29:Rat)⁻¹^60)
  have exactB : (((2^70:Nat):Rat))*((W:Rat)*(29:Rat)⁻¹^60)≤1 := by decide +kernel
  grind only

theorem word_bound {p h f s : Nat} (rough : 29≤p) :
    (word p h f s:Rat)≤(W:Rat)*max 0 (lower p h f s) := by
  have wpos : 0≤(W:Rat) := Rat.natCast_nonneg
  have nn := Rat.mul_nonneg wpos (show 0≤max 0 (lower p h f s) by grind)
  by_cases small : h≤2^70
  · rw [word,ite_eq_left small]
    by_cases zero : W*(h*p^2-missing p f s)/Rough.den p=0
    · simpa only [zero,Nat.zero_sub,Rat.natCast_ofNat] using nn
    · have diff : missing p f s≤h*p^2 := by
        apply Classical.byContradiction; intro n
        have z : h*p^2-missing p f s=0 := by omega
        simp [z] at zero
      have he := congrArg (fun z : Nat => (z:Rat)) (Nat.sub_add_cancel diff)
      rw [Rat.natCast_add] at he
      have ds : 0<(Rough.den p:Rat) := Rat.natCast_pos.mpr (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
      have cot := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self (W*(h*p^2-missing p f s)) (Rough.den p))
      rw [Rat.natCast_mul,Rat.natCast_mul W] at cot
      have id : ideal p h f s*(Rough.den p:Rat)=((h*p^2-missing p f s:Nat):Rat) := by
        have left := Rat.div_mul_cancel (a:=((h*p^2:Nat):Rat)) (Rat.ne_of_gt ds)
        have right := Rat.div_mul_cancel (a:=(missing p f s:Rat)) (Rat.ne_of_gt ds)
        unfold ideal; grind only
      have l : ((W*(h*p^2-missing p f s)/Rough.den p:Nat):Rat)≤(W:Rat)*ideal p h f s := by
        apply Rat.le_of_mul_le_mul_right _ ds; rw [Rat.mul_assoc,id]; exact cot
      have cast := congrArg (fun n : Nat => (n:Rat)) (Nat.sub_add_cancel (Nat.pos_of_ne_zero zero))
      rw [Rat.natCast_add] at cast
      have e := depth_error rough small
      have m := Rat.mul_le_mul_of_nonneg_left (show lower p h f s≤max 0 (lower p h f s) by grind) wpos
      apply Rat.le_trans _ m
      unfold lower
      have algebra (z v A X Y T : Rat) (l : v≤A*X) (c : z+1=v) (e : A*Y*T≤1) : z≤A*(X-Y*T) := by grind only
      exact algebra _ _ _ _ _ _ l cast e
  · simpa only [word,ite_eq_right small,Rat.natCast_ofNat] using nn

def hingeWord (a x y : Nat) := min (10000*y) (10000*(x+y)-a*W)/(10000-a)

theorem hinge_bound (b : PrimeStage) {a x y : Nat} {X Y : Rat} (cap : a≤5000) (rate : b.δ=(a:Rat)/10000)
    (hx : (x:Rat)≤(W:Rat)*X) (hy : (y:Rat)≤(W:Rat)*Y) :
    (hingeWord a x y:Rat)≤(W:Rat)*(Fibre.cap b.δ*min Y (max 0 (X+Y-b.δ))) := by
  have pos : 0<(W:Rat) := by decide +kernel
  have cpos := Rat.le_of_lt (Fibre.cap_pos b.delta_lt)
  have Ypos : 0≤Y := by
    have yn := Rat.natCast_nonneg (a:=y)
    apply Rat.le_of_mul_le_mul_right (c:=(W:Rat)) _ pos; rw [Rat.zero_mul,Rat.mul_comm Y]; exact Rat.le_trans yn hy
  have non : 0≤min Y (max 0 (X+Y-b.δ)) := by grind
  have den := congrArg (fun n : Nat => (n:Rat)) (Nat.sub_add_cancel (show a≤10000 by omega))
  rw [Rat.natCast_add,Rat.natCast_ofNat] at den
  have ident : (10000-a:Nat)*Fibre.cap b.δ=(10000:Rat) := by have H := Fibre.cap_cancel b.delta_lt; rw [rate] at H; grind only
  unfold hingeWord; apply FixedLaw.floor_bound (by omega)
  rw [show (W:Rat)*(Fibre.cap b.δ*min Y (max 0 (X+Y-b.δ)))*(10000-a:Nat)=(10000-a:Nat)*Fibre.cap b.δ*((W:Rat)*min Y (max 0 (X+Y-b.δ))) by grind only,ident]
  let t:=min (10000*y) (10000*(x+y)-a*W)
  have L := Rat.natCast_le_natCast.mpr (Nat.min_le_left (10000*y) (10000*(x+y)-a*W))
  change (t:Rat)≤((10000*y:Nat):Rat) at L; rw [Rat.natCast_mul,Rat.natCast_ofNat] at L
  by_cases small : 10000*(x+y)≤a*W
  · rw [Nat.sub_eq_zero_of_le small,Nat.min_zero,Rat.natCast_ofNat]; have H := Rat.mul_nonneg (Rat.le_of_lt pos) non; grind only
  · have R := Rat.natCast_le_natCast.mpr (Nat.min_le_right (10000*y) (10000*(x+y)-a*W))
    change (t:Rat)≤((10000*(x+y)-a*W:Nat):Rat) at R
    have N := congrArg (fun n : Nat => (n:Rat)) (Nat.sub_add_cancel (show a*W≤10000*(x+y) by omega))
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at N
    change (t:Rat)≤_
    have scale := congrArg (fun z : Rat => z*10000) rate
    rw [Rat.div_mul_cancel (by decide)] at scale
    by_cases choose : Y≤max 0 (X+Y-b.δ)
    · rw [show min Y (max 0 (X+Y-b.δ))=Y by grind]; grind only
    · rw [show min Y (max 0 (X+Y-b.δ))=max 0 (X+Y-b.δ) by grind]
      have H : X+Y-b.δ≤max 0 (X+Y-b.δ) := by grind
      have B := Rat.mul_le_mul_of_nonneg_left H (Rat.le_of_lt pos); grind only

end CoveringSystems.SavingLedger.RoughStage
