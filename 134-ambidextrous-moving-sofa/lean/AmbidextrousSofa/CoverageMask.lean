import AmbidextrousSofa.Radix

namespace AmbidextrousSofa.Radix

/-- A mask stores the row numbers proved admissible for one numerical query. -/
def maskOf : List Nat → Nat
  | [] => 0
  | j::js => (1 <<< j) ||| maskOf js

theorem mem_mask {i : Nat} (js : List Nat) : (maskOf js).testBit i=true ↔ i ∈ js := by
  induction js with
  | nil => simp [maskOf]
  | cons j js ih =>
    simp only [maskOf,Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    tauto

def covers (mask : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | n+1,blob => mask.testBit (blob%65536) && covers mask n (blob >>> 56)

theorem coveredRows (bank : Bank) (mask : Nat) (P : Row → Prop) (n b : Nat)
    (h : covers mask n b=true) (valid : ∀ i,mask.testBit i=true → P (bank.get i)) :
    selectedRows bank P n b := by
  induction n generalizing b with
  | zero => trivial
  | succ n ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨valid _ hl,ih _ hr⟩

theorem mask_union {a b i : Nat} : (a ||| b).testBit i=true ↔ a.testBit i=true ∨ b.testBit i=true := by
  simp [Nat.testBit_or]

end AmbidextrousSofa.Radix
