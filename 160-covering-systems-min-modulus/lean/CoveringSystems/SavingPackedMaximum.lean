import CoveringSystems.SavingProjectionTriple

namespace CoveringSystems.SavingLedger.PackedLanes

def flags (n : Nat) := encode B n (fun _ => 2^159)

def maxTest (n amount left right : Nat) :=
  sized n amount && sized n left && sized n right &&
  decide ((((flags n+left-amount) ||| (flags n+right-amount)) &&& flags n)=flags n)

private theorem or_digit (bits x y i : Nat) :
    digit (2^bits) (x ||| y) i=digit (2^bits) x i ||| digit (2^bits) y i := by
  unfold digit
  rw [←Nat.pow_mul,←Nat.shiftRight_eq_div_pow,←Nat.shiftRight_eq_div_pow,←Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]

private theorem diff_lane {n amount upper i : Nat} (idx : i<n) (am : sized n amount=true) (up : sized n upper=true) :
    lane (flags n+upper-amount) i=2^159+lane upper i-lane amount i := by
  let d:=fun j => 2^159+lane upper j-lane amount j
  have sm (v : Nat) (ok : sized n v=true) (j : Nat) (hj : j<n) : lane v j<stop :=
    fits_bound (by decide) (by decide) hj ok
  have rep (v : Nat) (ok : sized n v=true) : encode B n (lane v)=v :=
    encode_digits (by decide) (of_decide_eq_true ok).1
  have E : encode B n d+amount=flags n+upper := by
    conv => lhs; rhs; rw [←rep amount am]
    conv => rhs; rhs; rw [←rep upper up]
    unfold flags; rw [←encode_add,←encode_add]
    apply encode_eq; intro j hj
    exact Nat.sub_add_cancel (by have := sm amount am j hj; change _≤2^159+_; dsimp only [stop] at this; omega)
  rw [show flags n+upper-amount=encode B n d by omega]
  exact digit_encode (by decide) idx (fun j hj => by
    have := sm upper up j hj; change 2^159+lane upper j-lane amount j<2^160; dsimp only [stop] at this; omega)

theorem max_sound {n amount left right i : Nat} (ok : maxTest n amount left right=true) (idx : i<n) :
    lane amount i≤max (lane left i) (lane right i) := by
  obtain ⟨prior,F⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨prior,R⟩:=Bool.and_eq_true_iff.mp prior
  obtain ⟨A,L⟩:=Bool.and_eq_true_iff.mp prior
  have E:=congrArg (fun x => lane x i) (of_decide_eq_true F)
  have guard : lane (flags n) i=2^159 := digit_encode (by decide) idx (fun j hj => by decide)
  change digit (2^160) (_ &&& _) _=_ at E
  rw [digit_and,or_digit] at E
  change (lane (flags n+left-amount) i ||| lane (flags n+right-amount) i) &&& lane (flags n) i=lane (flags n) i at E
  rw [guard,diff_lane idx A L,diff_lane idx A R] at E
  by_cases okLe : lane amount i≤max (lane left i) (lane right i)
  · exact okLe
  · have l : lane left i<lane amount i := by omega
    have r : lane right i<lane amount i := by omega
    have lo : 2^159+lane left i-lane amount i<2^159 := by omega
    have ro : 2^159+lane right i-lane amount i<2^159 := by omega
    have := Nat.or_lt_two_pow lo ro
    have bound:=Nat.and_le_left (n:=((2^159+lane left i-lane amount i) ||| (2^159+lane right i-lane amount i))) (m:=2^159)
    omega

end CoveringSystems.SavingLedger.PackedLanes
