import CoveringSystems.SavingDivisorPlanes

noncomputable section
namespace CoveringSystems.SavingLedger.RoughStage.DivisorBits.Catalogue
open PackedLanes PackedLanes.Arithmetic WordCounts Census.Summary DivisorModel Core PrimeIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8000
set_option exponentiation.threshold 16384

/-- Each prime power removes precisely its positive multiples from this plane. -/
def closedPlane (j : Nat) :=
  let q:=powers j
  let stride:=radix^q
  units 16 456-radix^(q-1)*((stride^(456/q)-1)/(stride-1))

private theorem planes_ok : rangeOK (fun j=>decide (closedPlane j=plane needs j 456)) 0 width=true := by decide +kernel

def counts (mask : Nat) := radix*countWord width 456 mask closedPlane

private theorem count_le (req : Nat→Nat) (w m : Nat) : count req w m≤m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih => rw [count];unfold present;split <;> omega

theorem lookup (mask m : Nat) (bound : m≤456) : get (counts mask) m=count needs mask m := by
  cases m with
  | zero => change (radix*countWord width 456 mask closedPlane)/radix^0%radix=0; simp
  | succ i =>
    have word:=countWord_eq needs mask 456 width closedPlane (fun j hj=>of_decide_eq_true (each planes_ok j hj))
      (fun t ht=>(requirements (d:=t+1) (by omega) (by omega)).1)
    change digit radix (radix*countWord width 456 mask closedPlane) (i+1)=_
    rw [digit_succ,Nat.mul_div_cancel_left _ (by decide : 0<radix),word]
    change get (_%radix^456) i=_
    rw [prefix_get _ _ _ (by omega)];apply digit_encode (by decide) (by omega)
    intro k hk;have := count_le needs mask (k+1);change _<65536;omega

theorem origin_word {ps n ds m} (hist : History ps n ds) (pr : ∀ p∈ps,IsPrime p)
    (reg : Regular 29 ds) (bound : m≤456) :
    upTo ds m=get (counts (code powers n smoothWidth)) m :=
  (originAt hist pr reg bound).trans (lookup _ _ bound).symm

end CoveringSystems.SavingLedger.RoughStage.DivisorBits.Catalogue
