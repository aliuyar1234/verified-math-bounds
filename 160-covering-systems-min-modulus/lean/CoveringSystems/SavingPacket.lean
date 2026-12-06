import CoveringSystems.SavingBinomial

namespace CoveringSystems.SavingLedger
open DivisorModel

abbrev probScale : Nat := 2^54

def mulDown (a b : Nat) := a*b/probScale

def powerDown (b n : Nat) : Nat :=
  if n=0 then probScale else
    let v:=powerDown b (n/2)
    let x:=mulDown v v
    if n%2=0 then x else mulDown x b
termination_by n
decreasing_by omega

private theorem down_sound {u v : Rat} {a b : Nat} (un : 0≤u)
    (x : (a:Rat)≤(probScale:Rat)*u) (y : (b:Rat)≤(probScale:Rat)*v) :
    (mulDown a b:Rat)≤(probScale:Rat)*(u*v) := by
  apply FixedLaw.floor_bound (by decide : 0<probScale)
  have L := Rat.mul_le_mul_of_nonneg_right x (Rat.natCast_nonneg (a:=b))
  have R := Rat.mul_le_mul_of_nonneg_left y (Rat.mul_nonneg (Rat.natCast_nonneg (a:=probScale)) un)
  rw [Rat.natCast_mul]; grind only

private theorem pow_sum (u : Rat) (m n : Nat) : u^(m+n)=u^m*u^n := by
  induction n with
  | zero => simp [Rat.mul_one]
  | succ n ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]

theorem powerDown_sound {u : Rat} (non : 0≤u) (b : Nat) (bound : (b:Rat)≤(probScale:Rat)*u) (n : Nat) :
    (powerDown b n:Rat)≤(probScale:Rat)*u^n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [powerDown]; split
    · rename_i h; subst n; simp [Rat.mul_one]
    · rename_i h; have half:=ih (n/2) (by omega)
      have sq:=down_sound (Rat.pow_nonneg non (n:=n/2)) half half
      split
      · rename_i even; have eq : n=n/2+n/2 := by omega
        rwa [congrArg (u^·) eq,pow_sum]
      · rename_i odd
        have eq : u^n=(u^(n/2)*u^(n/2))*u := by
          calc
            _ = u^(n/2+n/2+1) := congrArg (u^·) (by omega)
            _ = _ := by rw [Rat.pow_succ,pow_sum]
        rw [eq]; exact down_sound (Rat.mul_nonneg (Rat.pow_nonneg non) (Rat.pow_nonneg non)) sq bound

def retained (n base num den : Nat) : Nat → Nat
  | 0 => base
  | j+1 => retained n base num den j*(n-j)*num/((j+1)*den)

theorem retained_sound {n base num den : Nat} {d z : Rat} (dn : 0≤d) (zn : 0≤z) (denPos : 0<den)
    (weight : (num:Rat)≤d*(den:Rat)) (start : (base:Rat)≤(probScale:Rat)*z^n) (j : Nat) :
    (retained n base num den j:Rat)≤(probScale:Rat)*z^n*coefficient (n:Rat) j*d^j := by
  induction j with
  | zero => simpa [retained,coefficient,Rat.mul_one] using start
  | succ j ih =>
    have scale := Rat.mul_nonneg (Rat.natCast_nonneg (a:=probScale)) (Rat.pow_nonneg zn (n:=n))
    have cn : 0≤coefficient (n:Rat) (j+1) := by
      exact coefficient_positive n (j+1)
    by_cases small : n≤j
    · simp only [retained,Nat.sub_eq_zero_of_le small,Nat.mul_zero,Nat.zero_mul,Nat.zero_div,Rat.natCast_ofNat]
      exact Rat.mul_nonneg (Rat.mul_nonneg scale cn) (Rat.pow_nonneg dn)
    · have dj : 0<((j+1:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
      have eq := congrArg (fun t : Nat => (t:Rat)) (Nat.sub_add_cancel (by omega : j≤n))
      rw [Rat.natCast_add] at eq
      have ratio := Rat.div_mul_cancel (a:=(n:Rat)-(j:Rat)) (Rat.ne_of_gt dj)
      have nn : 0≤(probScale:Rat)*z^n*coefficient (n:Rat) j*d^j := Rat.mul_nonneg (Rat.mul_nonneg scale (coefficient_positive n j)) (Rat.pow_nonneg dn)
      have first:=Rat.mul_le_mul_of_nonneg_right ih (Rat.mul_nonneg (Rat.natCast_nonneg (a:=n-j)) (Rat.natCast_nonneg (a:=num)))
      have second:=Rat.mul_le_mul_of_nonneg_left weight (Rat.mul_nonneg nn (Rat.natCast_nonneg (a:=n-j)))
      apply FixedLaw.floor_bound (Nat.mul_pos (Nat.succ_pos _) denPos)
      simp only [Rat.natCast_mul]; rw [coefficient,Rat.pow_succ]
      have arrange (S c d F k a v : Rat) : S*(c*F)*(a*d)*(k*v) = (S*c*a)*((F*k)*d*v) := by grind only
      change _≤((probScale:Rat)*z^n)*(coefficient (n:Rat) j*(((n:Rat)-(j:Rat))/((j+1:Nat):Rat)))*(d^j*d)*(((j+1:Nat):Rat)*(den:Rat))
      have sub : ((n-j:Nat):Rat)=(n:Rat)-(j:Rat) := by grind only
      rw [arrange,ratio,← sub]
      let X:=(probScale:Rat)*z^n*coefficient (n:Rat) j*d^j
      let a:=(retained n base num den j:Rat)
      let t:=((n-j:Nat):Rat)
      change a*t*(num:Rat)≤X*(t*d*(den:Rat))
      calc
        a*t*(num:Rat) = a*(t*(num:Rat)) := Rat.mul_assoc ..
        _ ≤ X*(t*(num:Rat)) := first
        _ = X*t*(num:Rat) := (Rat.mul_assoc ..).symm
        _ ≤ X*t*(d*(den:Rat)) := second
        _ = _ := by simp only [Rat.mul_assoc]


end CoveringSystems.SavingLedger
