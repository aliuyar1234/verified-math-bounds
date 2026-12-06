import CoveringSystems.HeightAtoms

namespace CoveringSystems.HeightAtoms
open DivisorModel PrimeStage

/-- Fixed width fields in an integer literal. The index zero is the low field. -/
def field (bits word i : Nat) := (word >>> (bits*i)) % 2^bits

def slice (pages : Nat → Nat) (i : Nat) := field 64 (pages (i/64)) (i%64)

structure Geometry where
  size : Nat
  height : Nat → Nat
  parents : Nat → Nat

def parent (g : Geometry) (i e : Nat) := field 16 (g.parents i) e

def Linked (g : Geometry) : Prop :=
  ∀ i, i<g.size → ∀ e, e<60 → let t := parent g i e
    t=0 ∨ (t-1<g.size ∧ g.height (t-1)*(e+1)=g.height i)

def checkLink (g : Geometry) (i : Nat) := (List.range 60).all fun e => Id.run do
  let t := parent g i e
  return t==0 || (decide (t-1<g.size) && (g.height (t-1)*(e+1)==g.height i))

theorem linked_of_test {g : Geometry} (h : ∀ i, i<g.size → checkLink g i=true) : Linked g := by
  intro i hi e he
  have H := List.all_eq_true.mp (h i hi) e (List.mem_range.mpr he)
  simpa [beq_iff_eq] using H

def transition (g : Geometry) (old : Nat → Nat) (weights : Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | e+1 =>
    let t := parent g i e
    (if t=0 then 0 else field 64 weights e*old (t-1)) + transition g old weights i e

def checkWeights (p a k weights : Nat) := (List.range k).all fun e =>
  field 64 weights e == (e+1)*FixedLaw.probability p a e

def checkCells (g : Geometry) (old new : Nat → Nat) (k weights lo len : Nat) :=
  (List.range' lo len).all fun i => new i==0 || decide (new i*FixedLaw.scale ≤ transition g old weights i k)

def Good (g : Geometry) (r : Nat → Nat) (pre : List PrimeStage) := Valid pre g.height r g.size

private theorem transition_sum (g : Geometry) (i p a weights k : Nat) (old : Nat → Nat)
    (hw : ∀ e, e<k → field 64 weights e=(e+1)*FixedLaw.probability p a e) :
    transition g old weights i k = rowSum p a k (source old
      (fun e => if parent g i e=0 then none else some (parent g i e-1))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [transition,ih (fun _ h => hw _ (Nat.lt_succ_of_lt h))]
    simp only [rowSum,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,source]
    by_cases h : parent g i k=0
    · simp [h]
    · simp only [ite_eq_right h,hw _ (Nat.lt_succ_self _)]
      grind only

theorem row_valid (g : Geometry) (linked : Linked g) {pre : List PrimeStage} {old new : Nat → Nat}
    (valid : Good g old pre) (b : PrimeStage) {a k weights : Nat} (ha : a≤5000)
    (hs : b.δ=(a : Rat)/10000) (bound : k≤60) (depth : k≤b.depth+1)
    (weightsOK : checkWeights b.prime a k weights=true)
    (cellsOK : checkCells g old new k weights 0 g.size=true) :
    Good g new (pre++[b]) := by
  intro i hi
  have good := List.all_eq_true.mp cellsOK i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  have hc : new i*FixedLaw.scale≤transition g old weights i k := by
    rcases Bool.or_eq_true_iff.mp good with z|c
    · rw [beq_iff_eq.mp z,Nat.zero_mul]; exact Nat.zero_le _
    · exact of_decide_eq_true c
  rw [transition_sum (p:=b.prime) (a:=a) (hw:=fun e he =>
    beq_iff_eq.mp (List.all_eq_true.mp weightsOK e (List.mem_range.mpr he)))] at hc
  apply cell_sound valid b ha hs depth _ _ hc
  intro e j he hj
  have L := linked i hi e (Nat.lt_of_lt_of_le he bound)
  split at hj
  · contradiction
  · rename_i h; cases hj; exact L.resolve_left h

theorem cells_split (g : Geometry) (old new : Nat → Nat) (k weights l a b : Nat) :
    checkCells g old new k weights l (a+b)=
      (checkCells g old new k weights l a && checkCells g old new k weights (l+a) b) := by
  unfold checkCells; rw [← List.range'_append (m:=a) (n:=b),Nat.one_mul,List.all_append]

end CoveringSystems.HeightAtoms
