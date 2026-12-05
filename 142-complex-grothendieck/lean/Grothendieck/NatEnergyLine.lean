import Grothendieck.ListProjection

namespace Grothendieck.Harmonic

def nEnergyLine (m right rightPower : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => 0
  | n+1,u,left,w =>
    let x := w%2^320
    let a := (x-2^319)+(2^319-x)
    let e := ((a*a) <<< (100+2*left.log2.div2+rightPower))/((left*right) <<< 546)
    e+((nEnergyLine m right rightPower n (u+1) (left*(u+m+1)/(u+1)) (w >>> 320)) <<< 200)

private theorem absDiff (x y : ℕ) : ((x:ℤ)-(y:ℤ)).natAbs=(x-y)+(y-x) := by
  by_cases h : y≤x
  · rw [← Int.natCast_sub h,Int.natAbs_natCast,Nat.sub_eq_zero_of_le h,Nat.add_zero]
  · have hh : x≤y := by omega
    rw [← Int.natAbs_neg,neg_sub,← Int.natCast_sub hh,Int.natAbs_natCast,Nat.sub_eq_zero_of_le hh,Nat.zero_add]

set_option exponentiation.threshold 800 in
set_option maxRecDepth 8192 in
theorem nEnergyLine_eq (m right rightPower n u left w : ℕ) :
    (nEnergyLine m right rightPower n u left w : ℤ)=fastLine m right rightPower n u left (w:ℤ) := by
  induction n generalizing u left w with
  | zero => rfl
  | succ n ih =>
    have ha : ((w:ℤ)%productRadix-productBias).natAbs=
        (w%2^320-2^319)+(2^319-w%2^320) := by
      calc
        _ = (((w%2^320:ℕ):ℤ)-((2^319:ℕ):ℤ)).natAbs := by rw [Int.natCast_mod]; rfl
        _ = _ := absDiff _ _
    let v := left*(u+m+1)/(u+1)
    have htail : ((nEnergyLine m right rightPower n (u+1) v (w >>> 320) <<< 200 : ℕ) : ℤ)
        = (fastLine m right rightPower n (u+1) v ((w:ℤ) >>> 320)) <<< 200 :=
      (Int.natCast_shiftLeft _ _).trans (congrArg (fun z : ℤ => z <<< 200) (ih _ _ (w >>> 320)))
    let a := (w%2^320-2^319)+(2^319-w%2^320)
    have first : ((a*a) <<< (100+2*left.log2.div2+rightPower))/((left*right) <<< 546) =
        factoredEnergy ((w:ℤ)%productRadix-productBias) left right rightPower := by
      simp only [factoredEnergy,ha,pow_two,a]
    exact (Int.natCast_add ..).trans (congrArg₂ Int.add (congrArg Int.ofNat first) htail)

def natListLine (N m v h count : ℕ) (cols : Array ℤ) (right : Array ℕ) : ℤ :=
  let r := (v+1).ascFactorial h
  match listProjection N v cols right with
  | .ofNat n => nEnergyLine m r (2*r.log2.div2) count 0 m.factorial n
  | .negSucc n => fastLine m r (2*r.log2.div2) count 0 m.factorial (.negSucc n)

theorem natListLine_eq (N m v h count : ℕ) (cols : Array ℤ) (right : Array ℕ)
    (hc : cols.size=96) (hr : right.size=96) :
    natListLine N m v h count cols right=sampledLine N m v h count cols right := by
  rw [← listLine_eq _ _ _ _ _ _ _ hc hr,natListLine,listLine]
  cases listProjection N v cols right with
  | ofNat n => exact nEnergyLine_eq ..
  | negSucc n => rfl

end Grothendieck.Harmonic
