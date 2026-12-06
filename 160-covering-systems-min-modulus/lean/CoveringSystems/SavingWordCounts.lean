import CoveringSystems.SavingLaneArithmetic
import CoveringSystems.SavingMaskCutoff

namespace CoveringSystems.SavingLedger.RoughStage.WordCounts
open PackedLanes PackedLanes.Arithmetic DivisorModel Census.Summary

abbrev radix : Nat := 2^16
abbrev get (w m : Nat) := digit radix w m

theorem prefix_get (w n m : Nat) (inside : m<n) : get (w%radix^n) m=get w m := by
  have range : n=m+((n-m-1)+1) := by omega
  unfold get digit
  rw [show radix^n=radix^m*(radix^(n-m-1)*radix) by conv => lhs; rw [range,Nat.pow_add,Nat.pow_succ],
    Nat.mod_mul_right_div_self,Nat.mod_mul_left_mod]

theorem prefix_pack (w n : Nat) : w%radix^n=pack 16 n (get w) := by
  have short : w%radix^n<radix^n := Nat.mod_lt _ (Nat.pow_pos (by decide))
  rw [←encode_digits (by decide : 0<radix) short]
  exact encode_eq _ _ (fun i hi => prefix_get w n i hi)

def stripe (p n t : Nat) := pack 16 n (fun m => if m/p=t then 1 else 0)

private theorem initialUnits (n m : Nat) :
    pack 16 n (fun i => if i < m then 1 else 0) = units 16 (min n m) := by
  rw [units_eq (by decide : 0<16)]
  induction n generalizing m with
  | zero => simp [pack,encode]
  | succ n ih =>
    cases m with
    | zero =>
      have Z:=encode_mul radix (n+1) 0 (fun _=>0)
      simpa only [Nat.not_lt_zero,ite_false,Nat.min_zero,encode,Nat.zero_mul] using Z
    | succ m =>
      rw [show min (n+1) (m+1) = min n m+1 by omega]
      change (if 0<m+1 then 1 else 0) + radix*pack 16 n (fun i => if i+1<m+1 then 1 else 0) =
        1+radix*encode radix (min n m) (fun _=>1)
      simp only [Nat.zero_lt_succ,ite_true,Nat.add_lt_add_iff_right,ih]

def closedStripe (p n t : Nat) := units 16 (min n (p*(t+1))) - units 16 (min n (p*t))

theorem closedStripe_eq {p : Nat} (positive : 0<p) (n t : Nat) : closedStripe p n t=stripe p n t := by
  have add : stripe p n t+units 16 (min n (p*t))=units 16 (min n (p*(t+1))) := by
    rw [←initialUnits,←initialUnits,stripe,←encode_add]
    apply encode_eq; intro m _
    have low := Nat.le_div_iff_mul_le positive (x:=t) (y:=m)
    have high := Nat.div_lt_iff_lt_mul positive (x:=m) (y:=t+1)
    rw [Nat.mul_comm t p] at low
    rw [Nat.mul_comm (t+1) p] at high
    split <;> split <;> split <;> omega
  unfold closedStripe; omega

/-- The extra rough layer repeats the old count of floor(m/p) on an interval
of consecutive fields. No individual divisor is needed to move a whole word. -/
def copies (base : Nat) (stripes : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => copies base stripes k + get base k * stripes k

theorem copies_eq (p n base k : Nat) (cached : Nat → Nat)
    (covers : ∀ i, i<n → i/p<k) (correct : ∀ j, j<k → cached j=stripe p n j) :
    copies base cached k=pack 16 n (fun i => get base (i/p)) := by
  have part (t : Nat) (inside : t≤k) : copies base cached t = pack 16 n (fun i => if i/p<t then get base (i/p) else 0) := by
    induction t with
    | zero =>
      have Z:=encode_mul radix n 0 (fun _=>0)
      simpa only [copies,Nat.zero_mul,Nat.not_lt_zero,ite_false] using Z.symm
    | succ t ih =>
      rw [copies, ih (by omega),correct t (by omega),stripe,←encode_mul,←encode_add]
      apply encode_eq; intro i _
      by_cases old : i/p<t
      · simp [old, show i/p≠t by omega, show i/p<t+1 by omega]
      · by_cases eq : i/p=t
        · simp [eq]
        · simp [old,eq,show ¬i/p<t+1 by omega]
  rw [part k (Nat.le_refl k)]
  exact encode_eq _ _ (fun i hi => ite_eq_left (covers i hi))

def grow (_p e cut base k : Nat) (stripes : Nat → Nat) :=
  base%radix^(cut+1) + if e=0 then 0 else copies base stripes k

theorem grow_eq (p e cut base k : Nat) (cached : Nat → Nat)
    (covers : ∀ i, i≤cut → i/p<k) (correct : ∀ j, j<k → cached j=stripe p (cut+1) j) :
    grow p e cut base k cached = pack 16 (cut+1) (firstLayer p e (get base)) := by
  let n:=cut+1
  unfold grow
  rw [show cut+1=n from rfl, prefix_pack base n]
  by_cases zero : e=0
  · simp only [zero, ite_true, Nat.add_zero]
    apply encode_eq; intro m _; simp [firstLayer]
  · simp only [zero, ite_false]
    rw [copies_eq _ _ _ _ _ (fun i hi => covers i (by omega)) correct,←encode_add]
    apply encode_eq; intro m _; simp [firstLayer,zero]

/-- After the retained prefix, every requested surplus must fit in the height.
One guard-bit comparison checks all discarded fields. -/
def dropOK (n retained height grown rates : Nat) :=
  decide (ge 15 n (height*units 16 n) (grown+rates) / radix^retained = units 16 (n-retained))

theorem dropped {n retained height : Nat} {f t : Nat → Nat} {i : Nat}
    (small : height<2^15) (room : ∀ m, m<n → f m+t m<2^15)
    (ok : dropOK n retained height (pack 16 n f) (pack 16 n t)=true) (past : retained≤i) (inside : i<n) :
    t i+f i≤height := by
  let flags := fun i => if f i+t i≤height then 1 else 0
  have cmp : ge 15 n (height*units 16 n) (pack 16 n f+pack 16 n t) = pack 16 n flags := by
    rw [units_eq (by decide : 0<16),←encode_mul,←encode_add]
    simp only [Nat.mul_one]; exact ge_pack (fun _ _ => small) room
  have eq := of_decide_eq_true ok
  change ge 15 n (height*units 16 n) (pack 16 n f+pack 16 n t)/radix^retained = units 16 (n-retained) at eq
  rw [cmp, units_eq (by decide : 0<16)] at eq
  have line := congrArg (fun x => get x (i-retained)) eq
  have shift : get (pack 16 n flags / radix^retained) (i-retained)=get (pack 16 n flags) i := by
    unfold get digit
    rw [Nat.div_div_eq_div_mul,←Nat.pow_add, Nat.add_sub_cancel' past]
  have bounded (j : Nat) (_ : j<n) : flags j<radix := by unfold flags; split <;> decide
  change get (pack 16 n flags / radix^retained) (i-retained) = get _ (i-retained) at line
  rw [shift,show get (pack 16 n flags) i=flags i from digit_encode (by decide) inside bounded,
    show get (encode radix (n-retained) (fun _=>1)) (i-retained)=1 from
      digit_encode (by decide) (by omega) (fun _ _ => by decide)] at line
  unfold flags at line; split at line <;> omega

/-- A packed edge proves the complete divisor-count obligation for every list
represented by the parent state. -/
theorem edge {before after : Nat → Nat → Prop} {p e cut next height base dest k : Nat}
    {stripes rates : Nat → Nat} {ds : List Nat}
    (old : CutoffCounts before cut height (get base) ds) (rough : 29≤p)
    (positive : ∀ x∈ds, 0<x) (short : cut<29^2) (shrink : next≤cut)
    (asks : ∀ m r, after m r → before m r) (ratesBound : ∀ m r, after m r → r≤rates m)
    (covers : ∀ i, i≤cut → i/p<k) (correct : ∀ t, t<k → stripes t=stripe p (cut+1) t)
    (small : height*(e+1)<2^15)
    (room : ∀ m, m≤cut → firstLayer p e (get base) m+rates m<2^15)
    (same : dest%radix^(next+1) = grow p e cut base k stripes%radix^(next+1))
    (drop : dropOK (cut+1) (next+1) (height*(e+1)) (grow p e cut base k stripes) (pack 16 (cut+1) rates)=true) :
    CutoffCounts after next (height*(e+1)) (get dest) (extend p ds e) := by
  rw [grow_eq p e cut base k stripes covers correct] at same drop
  apply old.advance rough e positive short shrink asks
  · intro m hm
    have eq := congrArg (fun x => get x m) same
    rw [prefix_get _ _ _ (by omega),prefix_get _ _ _ (by omega)] at eq
    exact eq.trans (digit_encode (by decide) (by omega) (fun i hi => by have := room i (by omega); change _<65536; omega))
  · intro m r ask past within
    have := dropped small (fun i hi => room i (by omega)) drop (by omega : next+1≤m) (by omega : m<cut+1)
    have := ratesBound m r ask; omega

end CoveringSystems.SavingLedger.RoughStage.WordCounts
