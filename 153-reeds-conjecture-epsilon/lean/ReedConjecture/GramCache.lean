import ReedConjecture.Gram0_0
import ReedConjecture.Gram2_0
import ReedConjecture.Gram2_1
import ReedConjecture.Gram4_1
import ReedConjecture.Gram4_3
import ReedConjecture.Gram4_7
import ReedConjecture.Gram4_12
import ReedConjecture.Gram4_13
import ReedConjecture.Gram4_15
import ReedConjecture.Gram4_30
import ReedConjecture.Gram4_31
import ReedConjecture.Gram4_63
namespace Reed.Bitmap
def gramTable : Nat → Nat → List (Nat × Nat × Nat)
  | 0,0 => gramTable0_0
  | 2,0 => gramTable2_0
  | 2,1 => gramTable2_1
  | 4,1 => gramTable4_1
  | 4,3 => gramTable4_3
  | 4,7 => gramTable4_7
  | 4,12 => gramTable4_12
  | 4,13 => gramTable4_13
  | 4,15 => gramTable4_15
  | 4,30 => gramTable4_30
  | 4,31 => gramTable4_31
  | 4,63 => gramTable4_63
  | _,_ => []
def cachedGram (t rt a b : Nat) := match (gramTable t rt).find? (fun (x,y,_) => x==a && y==b) with | some q => q.2.2 | none => gram t rt a b
theorem gramTable_valid (t rt : Nat) : (gramTable t rt).all (fun (a,b,v) => v == gram t rt a b) = true := by
  unfold gramTable
  split
  next => exact gramTable0_0_valid
  next => exact gramTable2_0_valid
  next => exact gramTable2_1_valid
  next => exact gramTable4_1_valid
  next => exact gramTable4_3_valid
  next => exact gramTable4_7_valid
  next => exact gramTable4_12_valid
  next => exact gramTable4_13_valid
  next => exact gramTable4_15_valid
  next => exact gramTable4_30_valid
  next => exact gramTable4_31_valid
  next => exact gramTable4_63_valid
  next => rfl
theorem cachedGram_correct (t rt a b : Nat) : cachedGram t rt a b = gram t rt a b := by
  unfold cachedGram
  split
  next q h =>
    obtain ⟨x,y,v⟩ := q
    have eq := List.find?_some h
    have valid := List.all_eq_true.mp (gramTable_valid t rt) _ (List.mem_of_find?_eq_some h)
    simp at eq valid
    obtain ⟨rfl,rfl⟩ := eq
    exact valid
  next => rfl
end Reed.Bitmap
