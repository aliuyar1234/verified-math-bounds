import CoveringSystems.SavingScaledSource

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel PrimeStage Census.Summary

theorem increment_word (b : PrimeStage) {a : Nat} (rough : 29≤b.prime) (cap : a≤5000)
    (rate : b.δ=(a:Rat)/10000) (h r : Nat) (count : Nat → Nat) (j : Nat) :
    (inc b.prime a h r count j:Rat)≤(W:Rat)*incrementQuote b h count r j := by
  let C:=columnQuote b.prime h count r
  let c:=col b.prime h r count
  have cells (v : Nat) : (c v:Rat)≤(W:Rat)*C v := word_bound rough
  have sum (v : Nat) : (colSum c v:Rat)≤(W:Rat)*accumulated C v := by
    induction v with
    | zero => exact cells 0
    | succ i ih =>
      rw [colSum,accumulated,Rat.natCast_add,Rat.mul_add]
      have B:=cells (i+1); grind only
  exact hinge_bound b cap rate (sum j) (cells (j+1))

theorem normalized_local (b : PrimeStage) {a : Nat} (rough : 29≤b.prime) (depth : 60≤b.depth)
    (cap : a≤5000) (rate : b.δ=(a:Rat)/10000) (ds : List Nat) (pos : ∀ t∈ds,0<t)
    (cut : Nat → Nat) (counts : ∀ m,m<29^2 → upTo ds m≤cut m) (r j l : Nat) (rp : 0<r) (low : l≤ds.length) :
    (inc b.prime a l r cut j:Rat)*(ds.length:Rat)≤(W:Rat)*chargeDelta 13225 r j b ds*(l:Rat) := by
  have L:=Rat.mul_le_mul_of_nonneg_right (increment_word b rough cap rate l r cut j) (Rat.natCast_nonneg (a:=ds.length))
  have C:=Rat.mul_le_mul_of_nonneg_left (scale_to_actual b rough depth ds pos cut counts r j l rp low) (Rat.natCast_nonneg (a:=W))
  rw [←Rat.mul_assoc,←Rat.mul_assoc] at C; exact Rat.le_trans L C

theorem normalized_jet (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat) {a k r j l v localWord : Nat}
    (cap : a≤5000) (rate : b.δ=(a:Rat)/10000) (depth : k≤b.depth+1)
    (localBound : (localWord:Rat)*(ds.length:Rat)≤(W:Rat)*chargeDelta 13225 r j b ds*(l:Rat))
    (future : Nat → Nat) (bound : ∀ e,e<k → (future e:Rat)*(ds.length:Rat)≤(W:Rat)*delta 13225 r j bs (extend b.prime ds e)*(l:Rat))
    (size : 0<ds.length) (pay : v≤localWord+FixedLaw.lower b.prime a k future) :
    (v:Rat)*(ds.length:Rat)≤(W:Rat)*delta 13225 r j (b::bs) ds*(l:Rat) := by
  let m:=(W:Rat)*(l:Rat)/(ds.length:Rat)
  have sizePos:=Rat.natCast_pos.mpr size
  have eq : m*(ds.length:Rat)=(W:Rat)*(l:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt sizePos)
  have po : 0≤m := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (Rat.le_of_lt (Rat.inv_pos.mpr sizePos))
  have scaled (e : Nat) (he : e<k) : (future e:Rat)≤delta 13225 r j bs (extend b.prime ds e)*m := by
    apply Rat.le_of_mul_le_mul_right _ sizePos
    have H:=bound e he; rw [Rat.mul_assoc,eq]; grind only
  have M:=FixedLaw.lower_sound b cap rate depth future (fun e => delta 13225 r j bs (extend b.prime ds e)*m)
    (fun e => Rat.mul_nonneg (delta_nonneg ..) po) scaled
  rw [mass_mul_right] at M
  have C:=Rat.mul_le_mul_of_nonneg_right M (Rat.le_of_lt sizePos)
  rw [Rat.mul_assoc,eq] at C
  have B:=Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr pay) (Rat.le_of_lt sizePos)
  rw [Rat.natCast_add,Rat.add_mul] at B; rw [delta_step]; grind only

def replyWord (p : Nat) (price : Nat → Nat) := ((List.range 8).map (fun i => price (min i 2)/p^(i+1))).sum

theorem reply_bound (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat) (depth : 8≤b.depth+1)
    (price : Nat → Nat) (bound : ∀ j,j<3 → (price j:Rat)≤(W:Rat)*delta 13225 b.prime j bs ds) :
    (replyWord b.prime price:Rat)≤(W:Rat)*(b.u*(mass (Exponent.positiveLaw b.u b.depth)
      (fun e => scalarCost 13225 bs (extend b.prime ds e))-scalarCost 13225 bs ds)) := by
  let f:=fun i => (price (min i 2):Rat)/(W:Rat)
  have I (i : Nat) : f i≤delta 13225 b.prime i bs ds := by
    apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<(W:Rat))
    dsimp only [f]; rw [Rat.div_mul_cancel (by decide : (W:Rat)≠0)]
    have J:=bound (min i 2) (by omega)
    have mono {u v : Nat} (le : u≤v) : delta 13225 b.prime u bs ds≤delta 13225 b.prime v bs ds := by
      induction le with
      | refl => exact Rat.le_refl
      | step _ ih => exact Rat.le_trans ih (delta_increasing _ _ _ (by have := b.oneLt; omega) _ _)
    have C:=Rat.mul_le_mul_of_nonneg_left (mono (Nat.min_le_left i 2)) (Rat.natCast_nonneg (a:=W))
    rw [Rat.mul_comm (delta ..)]; exact Rat.le_trans J C
  have B:=Rat.mul_le_mul_of_nonneg_left (geometric_response 13225 b bs ds depth f (fun i _ => I i)) (Rat.natCast_nonneg (a:=W))
  rw [←FixedLaw.sum_scale] at B
  have part (i : Nat) (_hi : i∈List.range 8) :
      ((price (min i 2)/b.prime^(i+1):Nat):Rat)≤(W:Rat)*(b.u^(i+1)*f i) := by
    have pp: 0<b.prime := by have := b.oneLt; omega
    apply FixedLaw.floor_bound (Nat.pow_pos pp)
    have unit:=PrimeStep.power_inv_cancel (p:=b.prime) pp (i+1)
    change ((b.prime^(i+1):Nat):Rat)*b.u^(i+1)=1 at unit
    have norm : f i*(W:Rat)=(price (min i 2):Rat) := Rat.div_mul_cancel (by decide : (W:Rat)≠0)
    calc
      _ = (f i*(W:Rat))*(((b.prime^(i+1):Nat):Rat)*b.u^(i+1)) := by rw [norm,unit,Rat.mul_one]
      _ ≤ (W:Rat)*(b.u^(i+1)*f i)*((b.prime^(i+1):Nat):Rat) := by grind only
  have cast (xs : List Nat) (f : Nat → Nat) : ((xs.map f).sum:Rat)=(xs.map (fun x => (f x:Rat))).sum := by
    induction xs with
    | nil => rfl
    | cons h t ih => simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]
  unfold replyWord; rw [cast]; exact Rat.le_trans (FixedLaw.sum_bound part) B

end CoveringSystems.SavingLedger.RoughStage
