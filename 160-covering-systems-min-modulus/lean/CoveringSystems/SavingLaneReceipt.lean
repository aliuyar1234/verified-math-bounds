import CoveringSystems.SavingLaneBatch

namespace CoveringSystems.SavingLedger.PackedLanes.Batch
open Arithmetic RoughStage ProfileCell Census.Summary

structure GainInputs where
  low : Nat
  high : Nat
  discount : Nat
  fee : Nat
  base : Nat
  target : Nat
  children : Nat → Nat
  replies : Nat → Nat

abbrev laneAt (word i : Nat) := digit (2^256) word i

def GainInputs.cash (x : GainInputs) (k e : Nat) := if e≤k then x.children e else 0
def GainInputs.reply (x : GainInputs) (j : Nat) := if j<3 then x.replies j else 0

def GainInputs.header (x : GainInputs) (n k : Nat) :=
  [x.low,x.high,x.discount].all (bounded n 64) && [x.fee,x.base,x.target].all (bounded n 75) &&
    rangeOK (fun e => bounded n 75 (x.children e)) 0 (k+1) && rangeOK (fun j => bounded n 75 (x.replies j)) 0 3

def GainInputs.payment (x : GainInputs) (n p k fl fh : Nat) :=
  gain n p k fl fh x.low x.high x.discount x.fee (x.cash k) x.reply

def GainInputs.test (x : GainInputs) (n p k fl fh : Nat) :=
  checkLe n x.target (Charge.upper n x.base (x.payment n p k fl fh))

private theorem small_sum (l : List Nat) (f : Nat → Nat) (M : Nat) (bound : ∀ a∈l, f a≤M) :
    (l.map f).sum≤l.length*M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := ih (fun v hv=>bound v (List.mem_cons_of_mem _ hv))
    have A:=bound a (by simp); simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul];omega

/-- One tested word comparison certifies the scalar saving at every position,
including both density branches, all positive exponents and all reply terms. -/
theorem GainInputs.price_at (x : GainInputs) {n p k fl fh : Nat} (prime : 0<p) (pSmall : p<2^16)
    (flb : fl≤2^64) (fhb : fh≤2^64) (header : x.header n k=true) (receipt : x.test n p k fl fh=true)
    (i : Nat) (idx : i<n) :
    laneAt x.target i ≤ max (laneAt x.base i)
      (step (2^64) ⟨laneAt x.low i,laneAt x.high i,fl,fh,laneAt x.discount i,laneAt x.fee i⟩
        (laneAt (x.cash k 0) i) (positives p (fun e=>laneAt (x.cash k e) i) 0 k)
        (replyWord p (fun j=>laneAt (x.reply j) i))) := by
  obtain ⟨rest,rr⟩:=Bool.and_eq_true_iff.mp header
  obtain ⟨rest,cc⟩:=Bool.and_eq_true_iff.mp rest
  obtain ⟨rates,values⟩:=Bool.and_eq_true_iff.mp rest
  have W0 := List.all_eq_true.mp rates x.low (by simp)
  have W1 := List.all_eq_true.mp rates x.high (by simp)
  have WD := List.all_eq_true.mp rates x.discount (by simp)
  have PF := List.all_eq_true.mp values x.fee (by simp)
  have PB := List.all_eq_true.mp values x.base (by simp)
  have PT := List.all_eq_true.mp values x.target (by simp)
  have zero : bounded n 75 0=true := by unfold bounded; simp [Nat.pow_pos]
  have C (e : Nat) : bounded n 75 (x.cash k e)=true := by
    unfold cash;split
    · exact each cc e (by omega)
    · exact zero
  have R (j : Nat) : bounded n 75 (x.reply j)=true := by
    unfold reply;split
    · exact each rr j (by omega)
    · exact zero
  have smallRate {word} (test : bounded n 64 word=true) (j : Nat) (hj : j<n) : laneAt word j≤2^64 :=
    Nat.le_of_lt (bounded_field (by decide) test hj)
  have smallPrice {word} (test : bounded n 75 word=true) (j : Nat) (hj : j<n) : laneAt word j<2^80 :=
    Nat.lt_trans (bounded_field (by decide) test hj) (by decide)
  have rlim (j : Nat) (hj : j<n) : replyWord p (fun l=>laneAt (x.reply l) j)<2^80 := by
    have B := small_sum (List.range 8) (fun u=>laneAt (x.reply (min u 2)) j/p^(u+1)) (2^75)
      (fun u _ => Nat.le_trans (Nat.div_le_self ..) (Nat.le_of_lt (bounded_field (by decide) (R _) hj)))
    simp only [List.length_range] at B; exact Nat.lt_of_le_of_lt B (by decide : 8*2^75<2^80)
  let cost := fun j => step (2^64) ⟨laneAt x.low j,laneAt x.high j,fl,fh,laneAt x.discount j,laneAt x.fee j⟩
        (laneAt (x.cash k 0) j) (positives p (fun e=>laneAt (x.cash k e) j) 0 k) (replyWord p (fun l=>laneAt (x.reply l) j))
  have Y (j : Nat) (hj : j<n) := Law.positive_bounded prime k 0 _ (fun e=>smallPrice (C e) j hj)
  have bound (j : Nat) (hj : j<n) : cost j < 2^255 := by
    have costFull:= Charge.mix_small flb (smallPrice (C 0) j hj) (Y j hj)
    have fee:=smallPrice PF j hj; unfold cost step;dsimp only;omega
  have result : x.payment n p k fl fh = pack 256 n cost := by
    unfold payment
    rw [←bounded_pack W0,←bounded_pack W1,←bounded_pack WD,←bounded_pack PF,
      show x.cash k=(fun e=>pack 256 n (laneAt (x.cash k e))) from funext (fun e=>(bounded_pack (C e)).symm),
      show x.reply=(fun j=>pack 256 n (laneAt (x.reply j))) from funext (fun j=>(bounded_pack (R j)).symm)]
    apply gain_eq _ _ prime pSmall flb fhb (smallRate W0) (smallRate W1) (smallRate WD) (smallPrice PF)
      (fun e => smallPrice (C e)) (fun l j hj=>Nat.lt_trans (smallPrice (R l) j hj) (by decide)) Y rlim
  have baseLim (j : Nat) (hj : j<n) : laneAt x.base j<2^255 := Nat.lt_trans (smallPrice PB j hj) (by decide)
  unfold test at receipt
  rw [result,←bounded_pack PB,Charge.upper_eq baseLim bound,←bounded_pack PT] at receipt
  exact checked (fun j hj => Nat.lt_trans (smallPrice PT j hj) (by decide))
    (fun j hj => by have := baseLim j hj; have := bound j hj;omega) receipt idx

end CoveringSystems.SavingLedger.PackedLanes.Batch
