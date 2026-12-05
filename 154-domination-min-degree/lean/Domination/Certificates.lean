import Domination.Graph

namespace Domination

inductive Row where | four | five | six
  deriving DecidableEq, Repr

def Row.params : Row → Params
  | .four => ⟨4, 369, 133, fun | 0 => 0 | 1 => 59 | 2 => 68 | 3 => 76 | _ => 84⟩
  | .five => ⟨5, 6208, 2038, fun | 0 => 0 | 1 => 834 | 2 => 995 | 3 => 1116
                                   | 4 => 1226 | _ => 1336⟩
  | .six => ⟨6, 528000, 159720, fun | 0 => 0 | 1 => 61380 | 2 => 74760 | 3 => 85060
                                     | 4 => 93395 | 5 => 99329 | _ => 105263⟩

def Params.rate (P : Params) : Nat → Nat
  | 0 => 0
  | 1 => P.b 1 - P.b 0
  | k+2 => min (P.rate (k+1)) (P.b (k+2) - P.b (k+1))

def Params.stageRate (P : Params) (k : Nat) : Nat :=
  if k < P.d then P.rate (k+1) else 0

def uncoveredAfter (k m z : Nat) :=
  z - max 2 (((k+1)*z+m-1)/m)

def coverSteps (k m : Nat) : Nat → Nat
  | 0 => 0
  | z+1 => 1 + coverSteps k m (uncoveredAfter k m (z+1))
termination_by z => z
decreasing_by unfold uncoveredAfter; omega

def regularCost (k m : Nat) :=
  if k = 4 ∧ m = 11 then 3 else min k (2 + coverSteps k m (m-2*k))

/-- Cross-multiplied tests. All debits appear on the left of the inequality. -/
def headChecks (P : Params) : Prop :=
  let d := P.d
  let w := P.w
  let b := P.b
  let T := P.T
  T + (d+1)*b d ≤ (d+2)*w ∧
  ∀ i : Fin (d+1), let k := i.val
    (2 ≤ k → k < d →
      let j := k+2
      let t := if j ≤ d then P.rate j else 0
      T+j*b k ≤ b j+j*w+j*(d-k-1)*t) ∧
    (3 ≤ k →
      let t := P.stageRate k
      let U := w+(d-k)*t
      let gross := (k+1)*U
      let debit := k*b (k-1)
      let e := b (k-1)-b (k-2)
      T+debit ≤ gross+e+t ∧ T+debit ≤ gross+2*e ∧
      2*T+2*debit ≤ 2*gross+e+P.rate (k-1) ∧
      ∀ o : Fin (k*k+2), let m := o.val
        2*k ≤ m → k*m%2=0 → (k,m) ≠ (4,9) →
          if (k,m) = (3,8) ∨ (k,m) = (4,12)
          then k*(k-1) < 2*(m-k-1) ∧ (k-1)*T+k*b 1 ≤ (m-1)*U
          else regularCost k m*T ≤ m*U)

def localChecks (P : Params) : Prop :=
  let d := P.d
  let w := P.w
  let b := P.b
  let T := P.T
  let r := (d+1)/2
  let p := P.rate
  T+b 1 ≤ 3*w+(3*d-5)*p 3 ∧
  T+2*b 2 ≤ b 3+3*w+(3*d-7)*p 3 ∧
  T ≤ b 2+2*w+2*(d-1)*p 2 ∧
  (∀ L ∈ [4,7], ((L+2)/3)*T ≤ b 2+(L+1)*w+(d-1)*p 2+(L*(d-2)-1)*p 3) ∧
  T+b 1 ≤ 2*w+r*b 2+(d-r)*p 2+(d-1-r)*p 3 ∧
  (d=4 → 2*T+2*b 2 ≤ b 3+6*w+9*p 3 ∧ T+2*b 1 ≤ b 3+3*w+3*p 3 ∧
    2*T+b 1 ≤ b 3+5*w+8*p 3)

def chargeChecks (P : Params) : Prop :=
  let d := P.d
  let w := P.w
  let b := P.b
  let h := b 2-b 1
  let T := P.T
  3*h ≤ b 3 ∧ b 3 ≤ 3*b 1 ∧ 2*b 3 ≤ 3*b 2 ∧ T ≤ w+d*b 1 ∧
  (if d=4 then
    4*b 3 ≤ 3*103 ∧ 103 ≤ 4*b 1 ∧ 103 ≤ 2*b 2 ∧ 206 ≤ 4*b 3 ∧
    3*(4*b 3-206) ≤ 4*b 3 ∧ 2*T ≤ 4*w+206 ∧
    12*T ≤ 7*(4*w+2*(4*b 3-206)) ∧ 2*T ≤ 5*(w+2*P.rate 3)
  else
    6*T ≤ 4*(3*w+(d-2)*b 3) ∧ 9*T ≤ 7*(3*w+(d-2)*b 3) ∧
    2*T ≤ 5*(w+(d-2)*h))

instance (P : Params) : Decidable (headChecks P) := by unfold headChecks; infer_instance
instance (P : Params) : Decidable (localChecks P) := by unfold localChecks; infer_instance
instance (P : Params) : Decidable (chargeChecks P) := by unfold chargeChecks; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem head_certificates (r : Row) : headChecks r.params := by
  cases r <;> decide +kernel

theorem local_certificates (r : Row) : localChecks r.params := by
  cases r <;> decide +kernel

theorem charge_certificates (r : Row) : chargeChecks r.params := by
  cases r <;> decide +kernel

theorem cycle_cost_ratio (L : Nat) (hL : 3 ≤ L) (h4 : L ≠ 4) (h7 : L ≠ 7) :
    5*((L+2)/3) ≤ 2*L := by omega

end Domination
