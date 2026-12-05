import Grothendieck.EnergyLines

namespace Grothendieck.Harmonic

private theorem nextFactor (u m : ℕ) :
    (u+1).ascFactorial m*(u+m+1)/(u+1)=(u+2).ascFactorial m := by
  have hh := Nat.succ_ascFactorial (u+1) m
  rw [show u+m+1=u+1+m by omega,Nat.mul_comm,← hh,Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

def factoredEnergy (a : ℤ) (left right rightPower : ℕ) : ℕ :=
  (a.natAbs^2 <<< (100+2*left.log2.div2+rightPower))/((left*right) <<< 546)

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 800 in
private theorem factoredEnergy_eq (a : ℤ) (u m v h : ℕ) :
    factoredEnergy a ((u+1).ascFactorial m) ((v+1).ascFactorial h) (2*((v+1).ascFactorial h).log2.div2)=
      quantizedEnergy a u m v h := by
  unfold factoredEnergy quantizedEnergy Radial.orderScale energyGrid
  rw [show (denominator*Radial.shortGrid^2)^2=2^546 from by decide +kernel]
  simp only [Nat.shiftLeft_eq,pow_add,pow_mul']
  apply congrArg₂ Nat.div <;> ac_rfl

def fastLine (m right rightPower : ℕ) : ℕ → ℕ → ℕ → ℤ → ℤ
  | 0,_,_,_ => 0
  | n+1,u,left,w => (factoredEnergy (w%productRadix-productBias) left right rightPower:ℤ)+
      ((fastLine m right rightPower n (u+1) (left*(u+m+1)/(u+1)) (w >>> 320)) <<< 200)

theorem fastLine_eq (m v h n u : ℕ) (w : ℤ) :
    fastLine m ((v+1).ascFactorial h) (2*((v+1).ascFactorial h).log2.div2) n u ((u+1).ascFactorial m) w=
    energyLine m v h n u w := by
  induction n generalizing u w with
  | zero => rfl
  | succ n ih =>
    rw [fastLine,energyLine,factoredEnergy_eq,nextFactor,ih,Int.shiftLeft_eq,Int.shiftRight_eq_div_pow]
    simp only [Nat.cast_pow,Nat.cast_ofNat,tickRadix,productRadix]
    rw [mul_comm (energyLine ..)]

end Grothendieck.Harmonic
