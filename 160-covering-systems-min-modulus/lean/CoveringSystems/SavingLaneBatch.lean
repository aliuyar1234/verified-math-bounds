import CoveringSystems.SavingLaneLaw

namespace CoveringSystems.SavingLedger.PackedLanes.Batch
open Arithmetic RoughStage ProfileCell

private theorem concatenate (b m n : Nat) (f : Nat → Nat) :
    encode b (m+n) f = encode b m f+b^m*encode b n (fun i => f (m+i)) := by
  induction m generalizing f with
  | zero => simp [encode]
  | succ m ih =>
    rw [Nat.succ_add,encode,ih (fun i => f (i+1))]
    change f 0+b*(encode b m (fun i => f (i+1))+b^m*encode b n (fun i => f (m+i+1))) =
      (f 0+b*encode b m (fun i => f (i+1)))+b^(m+1)*encode b n (fun i => f (m+1+i))
    rw [Nat.mul_add,Nat.pow_succ,Nat.mul_comm (b^m) b,Nat.mul_assoc b (b^m),Nat.add_assoc]
    rw [show (fun i=>f (m+i+1))=(fun i=>f (m+1+i)) from funext (fun i=>by congr 1;omega)]

/-- A balanced builder gives logarithmic indexing depth for each input row. -/
def balanced (bits : Nat) (f : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => f start
  | k+1 => balanced bits f start k + (balanced bits f (start+2^k) k <<< (bits*2^k))

theorem balanced_eq (bits : Nat) (f : Nat → Nat) (start k : Nat) :
    balanced bits f start k = pack bits (2^k) (fun i => f (start+i)) := by
  induction k generalizing start with
  | zero => simp [balanced,pack,encode]
  | succ k ih =>
    rw [balanced,ih,ih,Nat.shiftLeft_eq,Nat.pow_mul,Nat.pow_succ 2 k,Nat.mul_two]
    simp only [pack]
    rw [concatenate (2^bits) (2^k) (2^k),Nat.mul_comm _ ((2^bits)^(2^k))]
    simp only [Nat.add_assoc]

def bounded (n bits word : Nat) := decide (word<(2^256)^n ∧ word &&& ((2^bits-1)*units 256 n)=word)

theorem bounded_pack {n bits x : Nat} (ok : bounded n bits x=true) : pack 256 n (digit (2^256) x)=x :=
  encode_digits (by decide) (of_decide_eq_true ok).1

theorem bounded_field {n bits x i : Nat} (width : bits≤256) (ok : bounded n bits x=true) (inside : i<n) :
    digit (2^256) x i<2^bits := by
  obtain ⟨len,mask⟩:=of_decide_eq_true ok
  have flags : (2^bits-1)*units 256 n=pack 256 n (fun _=>2^bits-1) := by
    rw [units_eq (by decide : 0<256),←encode_mul]; simp
  rw [flags] at mask
  have le:=Nat.pow_le_pow_right (n:=2) (by decide) width
  have digitMask (j : Nat) (_ : j<n) : 2^bits-1<2^256 := by have := Nat.two_pow_pos bits; omega
  have field:=congrArg (fun w=>digit (2^256) w i) mask
  rw [digit_and,digit_encode (Nat.two_pow_pos 256) inside digitMask,Nat.and_two_pow_sub_one_eq_mod] at field
  rw [←field]; exact Nat.mod_lt _ (Nat.two_pow_pos bits)

def checkLe (n lower upper : Nat) := decide (ge 255 n upper lower=units 256 n)

theorem checked {n : Nat} {f g : Nat → Nat} (lf : ∀ i, i<n → f i<2^255) (rg : ∀ i, i<n → g i<2^255)
    (yes : checkLe n (pack 256 n f) (pack 256 n g)=true) {i : Nat} (hi : i<n) : f i≤g i := by
  have matchFlags := of_decide_eq_true yes
  change ge 255 n (pack 256 n g) (pack 256 n f)=units 256 n at matchFlags
  rw [ge_pack rg lf,units_eq (by decide : 0<256)] at matchFlags
  have atLane:=congrArg (fun w=>digit (2^256) w i) matchFlags
  have bounds (j : Nat) (_ : j<n) : (if f j≤g j then 1 else 0)<2^256 := by split <;> decide
  have ones (j : Nat) (_ : j<n) : 1<2^256 := by decide
  change digit (2^256) (encode (2^256) n (fun i=>if f i≤g i then 1 else 0)) i = digit (2^256) _ i at atLane
  rw [digit_encode (Nat.two_pow_pos 256) hi bounds,digit_encode (Nat.two_pow_pos 256) hi ones] at atLane
  split at atLane <;> omega

def gain (n p k fl fh gl gh disc penalty : Nat) (child replies : Nat → Nat) :=
  Charge.payment n fl fh gl gh disc penalty (child 0) (Law.positive n p child 0 k) (Law.response n p replies)

theorem gain_eq {n p k fl fh : Nat} {gl gh disc fee : Nat → Nat} (child replies : Nat → Nat → Nat)
    (prime : 0<p) (short : p<2^16) (L : fl≤2^64) (U : fh≤2^64)
    (l : ∀ i, i<n → gl i≤2^64) (u : ∀ i, i<n → gh i≤2^64) (d : ∀ i, i<n → disc i≤2^64)
    (ff : ∀ i, i<n → fee i<2^80) (B : ∀ e i, i<n → child e i<2^80)
    (J : ∀ j i, i<n → replies j i<2^96)
    (Y : ∀ i, i<n → positives p (fun e => child e i) 0 k<2^80)
    (R : ∀ i, i<n → replyWord p (fun j => replies j i)<2^80) :
    gain n p k fl fh (pack 256 n gl) (pack 256 n gh) (pack 256 n disc) (pack 256 n fee)
      (fun e=>pack 256 n (child e)) (fun j=>pack 256 n (replies j)) =
      pack 256 n (fun i=>step (2^64) ⟨gl i,gh i,fl,fh,disc i,fee i⟩ (child 0 i)
        (positives p (fun e=>child e i) 0 k) (replyWord p (fun j=>replies j i))) := by
  unfold gain
  rw [Law.positive_eq child prime short B, Law.response_eq replies J, Charge.payment_eq L U l u d ff (B 0) Y R]

def increment (n p a k localWord : Nat) (child : Nat → Nat) := localWord+Law.mixture n p a k child

theorem increment_eq {n p a k : Nat} (earn : Nat → Nat) (child : Nat → Nat → Nat)
    (bound : ∀ i, i<n → ((List.range k).map (fun e => FixedLaw.probability p a e*child e i)).sum<2^159) :
    increment n p a k (pack 256 n earn) (fun e=>pack 256 n (child e)) =
      pack 256 n (fun i=>earn i+FixedLaw.lower p a k (fun e=>child e i)) := by
  unfold increment; rw [Law.mixture_eq child bound,←encode_add]

end CoveringSystems.SavingLedger.PackedLanes.Batch
