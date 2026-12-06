import CoveringSystems.CensusEvolution

namespace CoveringSystems.FixedLaw
open DivisorModel PrimeStage

/-- All true exponents at least k may share the same retained continuation. -/
theorem folded_mean (b : PrimeStage) {k : Nat} (hk : k≤b.depth) (f : Nat → Rat) :
    mass (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun e => f (min e (k+1))) =
      ((List.range (k+1)).map (fun e => Exponent.atom b.u (Fibre.cap b.δ) e*f e)).sum+
        Fibre.cap b.δ*b.u^(k+1)*f (k+1) := by
  let cut (e : Nat) := if e<k+1 then f e else 0
  let tail (e : Nat) := flag (decide (k+1≤e))*f (k+1)
  have both (e : Nat) : f (min e (k+1))=cut e+tail e := by
    by_cases h : e<k+1
    · simp [Nat.min_eq_left (Nat.le_of_lt h),cut,tail,h,Nat.not_le.mpr h,flag,Rat.zero_mul,Rat.add_zero]
    · have he := Nat.le_of_not_gt h
      simp [Nat.min_eq_right he,cut,tail,h,he,flag,Rat.one_mul,Rat.zero_add]
  rw [mass_congr _ both,mass_add,Exponent.sparse_mass _ _ _ (k+1) (by omega) cut
    (by intro v hv; simp [cut,Nat.not_lt.mpr hv])]
  congr 1
  · congr 1; apply List.map_congr_left; intro e he
    simp [cut,List.mem_range.mp he]
  · exact (mass_mul_right _ (fun e => flag (decide (k+1≤e))) _).trans
      (congrArg (·*f (k+1)) (Exponent.law_tail b.u (Fibre.cap b.δ) hk))

def massWord (p a w e : Nat) := if e=0 then w*(p*(10000-a)-10000)/(p*(10000-a))
  else w*10000*(p-1)/(p^(e+1)*(10000-a))

def tailWord (p a w k : Nat) := w*10000/(p^k*(10000-a))

private theorem cap_cast (b : PrimeStage) {a : Nat} (ha : a≤5000)
    (hs : b.δ=(a : Rat)/10000) : ((10000-a : Nat):Rat)*Fibre.cap b.δ=10000 := by
  have H := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel (by omega : a≤10000))
  rw [Rat.natCast_add] at H
  have c := Fibre.cap_cancel b.delta_lt; rw [hs] at c; grind only

theorem tailWord_le (b : PrimeStage) {a : Nat} (ha : a≤5000) (hs : b.δ=(a : Rat)/10000)
    (w k : Nat) : (tailWord b.prime a w k : Rat) ≤ (w : Rat)*(Fibre.cap b.δ*b.u^k) := by
  have hp := b.oneLt
  have power := PrimeStep.power_inv_cancel (p:=b.prime) (by omega) k
  change ((b.prime^k:Nat):Rat)*b.u^k=1 at power
  have cap := cap_cast b ha hs
  apply floor_bound (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
  simp only [Rat.natCast_mul,Rat.natCast_ofNat]
  calc
    _ = (w : Rat)*(((10000-a:Nat):Rat)*Fibre.cap b.δ)*(((b.prime^k:Nat):Rat)*b.u^k) := by rw [cap,power,Rat.mul_one]
    _ ≤ _ := by grind only

theorem massWord_le (b : PrimeStage) {a : Nat} (ha : a≤5000) (hs : b.δ=(a : Rat)/10000)
    (w e : Nat) : (massWord b.prime a w e : Rat) ≤ (w : Rat)*Exponent.atom b.u (Fibre.cap b.δ) e := by
  let p := b.prime
  let d := 10000-a
  have hp : 1<p := b.oneLt
  have hd : 0<d := by dsimp [d]; omega
  have cap : (d:Rat)*Fibre.cap b.δ=10000 := cap_cast b ha hs
  have recip : (p:Rat)*b.u=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega)))
  have den : 10000≤p*d := by
    have := Nat.mul_le_mul (show 2≤p by omega) (show 5000≤d by dsimp [d]; omega); omega
  have sub := congrArg (fun n : Nat => (n:Rat)) (Nat.sub_add_cancel den)
  have pm := congrArg (fun n : Nat => (n:Rat)) (show p-1+1=p by omega)
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at pm sub
  by_cases z : e=0
  · subst e; simp only [massWord,Exponent.atom,ite_true]
    apply floor_bound (Nat.mul_pos (by omega : 0<p) hd)
    change (↑(w*(p*d-10000)) : Rat) ≤ (w:Rat)*(1-Fibre.cap b.δ*b.u)*↑(p*d)
    have h : (Fibre.cap b.δ*b.u)*((p:Rat)*(d:Rat))=10000 := by
      calc
        _ = ((p:Rat)*b.u)*((d:Rat)*Fibre.cap b.δ) := by grind only
        _ = _ := by rw [recip,cap,Rat.one_mul]
    have id : (1-Fibre.cap b.δ*b.u)*((p:Rat)*(d:Rat))=((p*d-10000 : Nat):Rat) := by grind only
    rw [Rat.natCast_mul,Rat.natCast_mul,Rat.mul_assoc,id]; exact Rat.le_refl
  · simp only [massWord,Exponent.atom,ite_eq_right z]
    apply floor_bound (Nat.mul_pos (Nat.pow_pos (by omega : 0<p)) hd)
    have power := PrimeStep.power_inv_cancel (p:=p) (by omega) e
    change ((p^e : Nat):Rat)*b.u^e=1 at power
    have one : (1-b.u)*(p:Rat)=((p-1:Nat):Rat) := by grind only
    change (↑(w*10000*(p-1)) : Rat) ≤ (w:Rat)*(Fibre.cap b.δ*(1-b.u)*b.u^e)*↑(p^(e+1)*d)
    rw [Nat.pow_succ]; simp only [Rat.natCast_mul,Rat.natCast_ofNat]
    calc
      _ = (w:Rat)*((d:Rat)*Fibre.cap b.δ)*((1-b.u)*(p:Rat))*(((p^e:Nat):Rat)*b.u^e) := by rw [cap,one,power,Rat.mul_one]
      _ ≤ _ := by grind only

end CoveringSystems.FixedLaw
