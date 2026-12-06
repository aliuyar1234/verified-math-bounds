import CoveringSystems.SavingBinary

namespace CoveringSystems.SavingLedger

/-- Falling-factorial formula for a binomial coefficient, with rational arithmetic. -/
def coefficient (n : Rat) : Nat → Rat
  | 0 => 1
  | j+1 => coefficient n j*((n-(j:Rat))/((j+1:Nat):Rat))

private theorem coeff_step (n : Rat) (j : Nat) : coefficient n (j+1)=coefficient n j*((n-(j:Rat))/((j+1:Nat):Rat)) := rfl

private theorem ratio (n : Rat) (j : Nat) :
    coefficient (n+1) (j+1)*((j+1:Nat):Rat)=(n+1)*coefficient n j := by
  induction j with
  | zero => simp [coefficient,Rat.mul_one,Rat.one_mul,Rat.div_def,show (1:Rat)⁻¹=1 by decide +kernel]; grind only
  | succ j ih =>
    have cancel (t : Nat) (v : Rat) : v/((t+1:Nat):Rat)*((t+1:Nat):Rat)=v :=
      Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega)))
    rw [coeff_step (n+1) (j+1),Rat.mul_assoc,cancel]
    have align : n+1-((j+1:Nat):Rat)=n-(j:Rat) := by rw [Rat.natCast_add,Rat.natCast_ofNat]; grind only
    rw [align,coeff_step n j]
    have one := cancel j (n-(j:Rat))
    let D:=((j+1:Nat):Rat)
    let t:=(n-(j:Rat))/D
    change coefficient (n+1) (j+1)*(n-(j:Rat))=(n+1)*(coefficient n j*t)
    calc
      _ = coefficient (n+1) (j+1)*(t*D) := by rw [show t*D=n-(j:Rat) from one]
      _ = (coefficient (n+1) (j+1)*D)*t := by rw [Rat.mul_comm t D,Rat.mul_assoc]
      _ = _ := by rw [show coefficient (n+1) (j+1)*D=(n+1)*coefficient n j from ih,Rat.mul_assoc]


private theorem pascal (n : Rat) (j : Nat) : coefficient (n+1) (j+1)=coefficient n (j+1)+coefficient n j := by
  have t := ratio n j
  have den : 0<((j+1:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
  have unit := Rat.div_mul_cancel (a:=n-(j:Rat)) (Rat.ne_of_gt den)
  have C : ((j+1:Nat):Rat)=(j:Rat)+1 := by rw [Rat.natCast_add,Rat.natCast_ofNat]
  rw [coeff_step n j]
  let D:=((j+1:Nat):Rat)
  let A:=coefficient (n+1) (j+1)
  let B:=coefficient n j*((n-(j:Rat))/D)+coefficient n j
  have eq : A*D=B*D := by
    change _ = (coefficient n j*((n-(j:Rat))/D)+coefficient n j)*D
    rw [Rat.add_mul,Rat.mul_assoc,show (n-(j:Rat))/D*D=n-(j:Rat) from unit]
    rw [show A*D=(n+1)*coefficient n j from t,show D=(j:Rat)+1 from C]; grind only
  change A=B
  calc
    A = A*D/D := (Rat.mul_div_cancel (Rat.ne_of_gt den)).symm
    _ = _ := by rw [eq,Rat.mul_div_cancel (Rat.ne_of_gt den)]


theorem coefficient_positive (n j : Nat) : 0≤coefficient (n:Rat) j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => decide +kernel
    | succ j =>
      have vanish : ∀ i,coefficient 0 (i+1)=0 := by
        intro i; induction i with
        | zero => decide +kernel
        | succ i ih => rw [coefficient,ih,Rat.zero_mul]
      rw [show ((0:Nat):Rat)=0 by rfl,vanish]; exact Rat.le_refl
  | succ n ih =>
    cases j with
    | zero => change (0:Rat)≤1; decide
    | succ j => rw [Rat.natCast_add,Rat.natCast_ofNat,pascal]; exact Rat.add_nonneg (ih _) (ih _)

def binTerms (n : Nat) (d : Rat) (f : Nat → Rat) (h k : Nat) :=
  ((List.range k).map (fun j => coefficient (n:Rat) j*d^j*f (h*2^j))).sum

private theorem bin_terms_succ (n k : Nat) (d : Rat) (f : Nat → Rat) (h : Nat) :
    binTerms (n+1) d f h (k+1)=binTerms n d f h (k+1)+d*binTerms n d f (2*h) k := by
  have add (l m : Nat) (u : Rat) (g : Nat → Rat) (s : Nat) : binTerms l u g s (m+1)=binTerms l u g s m+coefficient (l:Rat) m*u^m*g (s*2^m) := by
    simp only [binTerms,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Rat.add_zero]
  induction k with
  | zero => simp [binTerms,coefficient,Rat.mul_one,Rat.one_mul,Rat.mul_zero,Rat.add_zero]
  | succ k ih =>
    rw [add (n+1) (k+1),ih,add n (k+1),add n k d f (2*h)]
    rw [Rat.natCast_add,Rat.natCast_ofNat,pascal,Rat.pow_succ,Nat.pow_succ]
    have eq : h*(2^k*2)=(2*h)*2^k := by ac_rfl
    rw [eq]; grind only

private theorem bin_terms_nonnegative {d : Rat} (non : 0≤d) (f : Nat → Rat) (fn : ∀ i,0≤f i) (n h k : Nat) :
    0≤binTerms n d f h k := DivisorModel.weight_nonneg _ _ (fun _ => Rat.mul_nonneg (Rat.mul_nonneg (coefficient_positive ..) (Rat.pow_nonneg non)) (fn _))

theorem retain_binary (n k : Nat) {z d : Rat} (zn : 0≤z) (prob : z≤1) (dn : 0≤d) (f : Nat → Rat)
    (fn : ∀ i,0≤f i) (h : Nat) : z^n*binTerms n d f h k≤binary z d f n h := by
  have binaryNon (n : Nat) (h : Nat) : 0≤binary z d f n h := by
    induction n generalizing h with
    | zero => exact fn _
    | succ n ih => exact Rat.add_nonneg (Rat.mul_nonneg zn (ih _)) (Rat.mul_nonneg dn (ih _))
  induction n generalizing h k with
  | zero =>
    cases k with
    | zero => simpa [binTerms,binary,Rat.mul_zero] using fn h
    | succ k =>
      have vanish : ∀ i,coefficient 0 (i+1)=0 := by
        intro i; induction i with
        | zero => decide +kernel
        | succ i ih => rw [coefficient,ih,Rat.zero_mul]
      have val : binTerms 0 d f h (k+1)=f h := by
        induction k with
        | zero => simp [binTerms,coefficient,Rat.one_mul,Rat.add_zero]
        | succ k ih =>
          change ((List.range ((k+1)+1)).map _).sum=_
          simp only [List.range_succ (n:=k+1),List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
          change binTerms 0 d f h (k+1)+(coefficient 0 (k+1)*_ * _+0)=_
          rw [ih,vanish,Rat.zero_mul,Rat.zero_mul,Rat.zero_add,Rat.add_zero]
      rw [val]; simp [binary,Rat.one_mul]
  | succ n ih =>
    cases k with
    | zero => simpa [binTerms,Rat.mul_zero] using binaryNon (n+1) h
    | succ k =>
      have S:=Rat.mul_le_mul_of_nonneg_left (ih (k:=k+1) (h:=h)) zn
      have T:=Rat.mul_le_mul_of_nonneg_left (ih (k:=k) (h:=2*h)) dn
      have base:=bin_terms_nonnegative dn f fn n (2*h) k
      have tilt:=Rat.mul_le_mul_of_nonneg_right prob (Rat.mul_nonneg dn (Rat.mul_nonneg (Rat.pow_nonneg zn (n:=n)) base))
      rw [bin_terms_succ,Rat.pow_succ,binary]; grind only

end CoveringSystems.SavingLedger
