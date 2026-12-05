import Grothendieck.AngularProduct

namespace Grothendieck.Harmonic

def expandWord : ℕ → ℕ → ℤ
  | 0,_ => 0
  | n+1,w => Radial.columnDigit w 0+productRadix*expandWord n (w >>> Radial.digitBits)

theorem expandWord_eq (n word : ℕ) : expandWord n word =
    packVector productRadix (fun u : Fin n => Radial.columnDigit word u.val) := by
  induction n generalizing word with
  | zero => simp [expandWord,packVector,pack]
  | succ n ih =>
    rw [expandWord,ih]
    conv_rhs => rw [packVector,List.ofFn_succ,pack]
    simp only [Fin.val_zero]
    congr 2
    unfold packVector
    congr 1
    apply congrArg List.ofFn
    funext i
    simp only [Radial.columnDigit,← Nat.shiftRight_add,Fin.val_succ,Nat.mul_add,Nat.mul_one]
    rw [Nat.add_comm Radial.digitBits]

def fieldColumn (s : Array ℤ) (k : Fin 97) (left : Fin 96 → ℤ) (j : Fin 96) : ℤ :=
  ∑ i : Fin 96, left i*field s i.val j.val k.val

def projectedColumn (N : ℕ) (columns : Fin 96 → ℤ) (right : Fin 96 → ℕ) (v : ℕ) : ℤ :=
  (∑ j : Fin 96, columns j*Radial.columnDigit (right j) v)+offset productRadix productBias N

theorem projectedColumn_eq (n : ℕ) (s : Array ℤ) (k : Fin 97) (left right : Fin 96 → ℕ)
    (expanded columns : Fin 96 → ℤ) (he : ∀ i, expanded i=expandWord n (left i))
    (hc : ∀ j, columns j=fieldColumn s k expanded j) (v : ℕ) :
    projectedColumn n columns right v=projectionWord n s k left right v := by
  simp only [projectedColumn,projectionWord,matrixWord,hc,fieldColumn,he,expandWord_eq]

end Grothendieck.Harmonic
