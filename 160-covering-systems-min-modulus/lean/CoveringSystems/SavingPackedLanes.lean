import CoveringSystems.SavingProfileWindow

namespace CoveringSystems.SavingLedger.PackedLanes
open HeightAtoms

def encode (base : Nat) : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f => f 0+base*encode base n (fun i => f (i+1))

theorem encode_add (base n : Nat) (f g : Nat → Nat) : encode base n (fun i => f i+g i)=encode base n f+encode base n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [encode,encode,encode,ih (fun i => f (i+1)) (fun i => g (i+1)),Nat.mul_add]; omega

theorem encode_mul (base n z : Nat) (f : Nat → Nat) : encode base n (fun i => z*f i)=z*encode base n f := by
  induction n generalizing f with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode,encode,ih (fun i => f (i+1)),Nat.mul_add]; congr 1; ac_rfl

theorem encode_eq (base n : Nat) {f g : Nat → Nat} (same : ∀ i,i<n → f i=g i) : encode base n f=encode base n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [encode,encode,same 0 (by omega),ih (fun i hi => same (i+1) (by omega))]

def digit (base x i : Nat) := x/base^i%base

theorem digit_succ (B x i : Nat) : digit B x (i+1)=digit B (x/B) i := by
  unfold digit; rw [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm B]

theorem digit_encode {B n i : Nat} {f : Nat → Nat} (pos : 0<B) (idx : i<n) (small : ∀ i,i<n → f i<B) :
    digit B (encode B n f) i=f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [encode]; cases i with
    | zero => simp [digit,Nat.mod_eq_of_lt (small 0 (by omega))]
    | succ i =>
      rw [digit_succ,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (small 0 (by omega)),Nat.zero_add]
      exact ih (by omega) (fun j hj => small (j+1) (by omega))

theorem encode_digits {B x n : Nat} (pos : 0<B) (small : x<B^n) : encode B n (digit B x)=x := by
  induction n generalizing x with
  | zero => simp only [Nat.pow_zero] at small; change 0=x; omega
  | succ n ih =>
    rw [encode,show (fun i => digit B x (i+1))=digit B (x/B) from funext (digit_succ B x),ih]
    · simpa only [digit,Nat.pow_zero,Nat.div_one,Nat.add_comm] using Nat.div_add_mod x B
    · apply (Nat.div_lt_iff_lt_mul pos).mpr; simpa only [Nat.pow_succ] using small

theorem digit_and (bits a b i : Nat) : digit (2^bits) (a &&& b) i=digit (2^bits) a i &&& digit (2^bits) b i := by
  unfold digit; rw [←Nat.pow_mul,←Nat.shiftRight_eq_div_pow,←Nat.shiftRight_eq_div_pow,←Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

def mask (bits n stop : Nat) := encode (2^bits) n (fun _ => stop-1)

def fits (bits n stop x : Nat) := decide (x<(2^bits)^n ∧ (x &&& mask bits n stop)=x)

theorem fits_bound {bits n stop x i : Nat} (hi : stop≤2^bits) (pos : 0<stop) (idx : i<n) (ok : fits bits n stop x=true) : digit (2^bits) x i<stop := by
  obtain ⟨_,andEq⟩:=of_decide_eq_true ok
  have atLane:=congrArg (fun y => digit (2^bits) y i) andEq
  rw [digit_and,show digit (2^bits) (mask bits n stop) i=stop-1 from digit_encode (Nat.two_pow_pos _) idx (fun _ _ => by omega)] at atLane
  have limit:=Nat.and_le_right (n:=digit (2^bits) x i) (m:=stop-1); omega

def above (bits n lhs rhs : Nat) :=
  let guards:=encode (2^(bits+1)) n (fun _ => 2^bits)
  decide (((guards+rhs-lhs) &&& guards)=guards)

/-- One high guard bit per digit checks all componentwise inequalities simultaneously. -/
theorem all_le {bits n : Nat} {f g : Nat → Nat} (fsmall : ∀ i,i<n → f i<2^bits) (gsmall : ∀ i,i<n → g i<2^bits)
    (ok : above bits n (encode (2^(bits+1)) n f) (encode (2^(bits+1)) n g)=true) {i : Nat} (idx : i<n) : f i≤g i := by
  let B:=2^(bits+1);let top:=2^bits;let guard:=encode B n (fun _ => top)
  let s:=fun i => top+g i-f i
  have pos : 0<top := Nat.two_pow_pos _
  have width : B=top+top := by dsimp only [B,top]; rw [Nat.pow_succ,Nat.mul_two]
  have sum : encode B n s+encode B n f=guard+encode B n g := by
    rw [←encode_add,←encode_add]; apply encode_eq; intro k hk; exact Nat.sub_add_cancel (by have := fsmall k hk; dsimp only [top]; omega)
  have diff : guard+encode B n g-encode B n f=encode B n s := by omega
  have H:=of_decide_eq_true ok
  change (guard+encode B n g-encode B n f) &&& guard=guard at H
  rw [diff] at H
  have K:=congrArg (fun x => digit B x i) H
  have u : digit B guard i=top := digit_encode (by omega) idx (fun _ _ => by omega)
  have v : digit B (encode B n s) i=s i := digit_encode (by omega) idx (fun k hk => by have := gsmall k hk; change top+g k-f k<B; omega)
  rw [show digit B (encode B n s &&& guard) i=digit B (encode B n s) i &&& digit B guard i from digit_and ..,u,v] at K
  have J:=Nat.and_le_left (n:=s i) (m:=top); change top+g i-f i &&& top=top at K; dsimp only [s] at J; omega

end CoveringSystems.SavingLedger.PackedLanes
