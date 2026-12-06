import CoveringSystems.SavingVirtual

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel PrimeStage Census.Summary

private theorem maxScale (x z : Rat) (non : 0≤z) : max 0 x*z=max 0 (x*z) := by
  by_cases le : 0≤x
  · have := Rat.mul_nonneg le non; grind
  · have := Rat.mul_le_mul_of_nonneg_right (show x≤0 by grind) non; grind

private theorem minScale (x y z : Rat) (non : 0≤z) : min x y*z=min (x*z) (y*z) := by
  by_cases le : x≤y
  · have := Rat.mul_le_mul_of_nonneg_right le non; grind
  · have := Rat.mul_le_mul_of_nonneg_right (show y≤x by grind) non; grind

theorem column_scale (b : PrimeStage) {l h : Nat} (le : l≤h) (count : Nat → Nat) (r v : Nat) :
    columnQuote b.prime l count r v*(h:Rat)≤columnQuote b.prime h count r v*(l:Rat) := by
  let p:=b.prime
  let den:=(Rough.den p:Rat)
  let f:=count (13224/p/r^v); let s:=count (13224/p^2/r^v)
  let m:=(missing p f s:Rat)/den
  let u:=((p:Rat)⁻¹^60*((p:Rat)-1)⁻¹)
  have hp:=b.oneLt
  have denPos : 0<den := Rat.natCast_pos.mpr (Nat.mul_pos (by dsimp only [p]; omega) (Nat.pow_pos (by dsimp only [p]; omega)))
  have nn : 0≤m := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr denPos))
  have M:=Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr le) nn
  have line (t : Nat) : lower p t f s=(t:Rat)*((p^2:Nat):Rat)/den-m-(t:Rat)*u := by
    dsimp only [lower,ideal,den,m,u]; rw [Rat.natCast_mul]
  change max 0 (lower p l f s)*(h:Rat)≤max 0 (lower p h f s)*(l:Rat)
  rw [maxScale _ _ Rat.natCast_nonneg,maxScale _ _ Rat.natCast_nonneg,line,line]
  rw [Rat.div_def,Rat.div_def]
  have first : (l:Rat)*((p^2:Nat):Rat)*den⁻¹*(h:Rat)=(h:Rat)*((p^2:Nat):Rat)*den⁻¹*(l:Rat) := by grind only
  have last : (l:Rat)*u*(h:Rat)=(h:Rat)*u*(l:Rat) := by grind only
  have L : ((l:Rat)*((p^2:Nat):Rat)*den⁻¹-m-(l:Rat)*u)*(h:Rat)≤((h:Rat)*((p^2:Nat):Rat)*den⁻¹-m-(h:Rat)*u)*(l:Rat) := by
    grind only
  grind

theorem increment_scale (b : PrimeStage) {l h : Nat} (le : l≤h) (count : Nat → Nat) (r j : Nat) :
    incrementQuote b l count r j*(h:Rat)≤incrementQuote b h count r j*(l:Rat) := by
  let C:=fun n => columnQuote b.prime n count r
  have col (i : Nat) : C l i*(h:Rat)≤C h i*(l:Rat) := column_scale b le count r i
  have sum (i : Nat) : accumulated (C l) i*(h:Rat)≤accumulated (C h) i*(l:Rat) := by
    induction i with
    | zero => exact col 0
    | succ i ih => have cp:=col (i+1); simp only [accumulated,Rat.add_mul]; grind only
  have H:=Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr le) b.δNonneg
  have A:=sum j; have P:=col (j+1)
  unfold incrementQuote; rw [Rat.mul_assoc,Rat.mul_assoc,minScale _ _ _ Rat.natCast_nonneg,minScale _ _ _ Rat.natCast_nonneg,
    maxScale _ _ Rat.natCast_nonneg,maxScale _ _ Rat.natCast_nonneg]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt (Fibre.cap_pos b.delta_lt))
  dsimp only [C] at A P
  have dist (a z k : Rat) : (a-z)*k=a*k-z*k := by grind only
  simp only [dist,Rat.add_mul]; grind

theorem scale_to_actual (b : PrimeStage) (rough : 29≤b.prime) (depth : 60≤b.depth) (ds : List Nat) (pos : ∀ t∈ds,0<t)
    (cut : Nat → Nat) (counts : ∀ m,m<29^2 → upTo ds m≤cut m) (r j l : Nat) (rp : 0<r) (low : l≤ds.length) :
    incrementQuote b l cut r j*(ds.length:Rat)≤chargeDelta 13225 r j b ds*(l:Rat) :=
  Rat.le_trans (increment_scale b low cut r j) (Rat.mul_le_mul_of_nonneg_right (increment_bound b rough depth ds pos cut counts r j rp) Rat.natCast_nonneg)

end CoveringSystems.SavingLedger.RoughStage
