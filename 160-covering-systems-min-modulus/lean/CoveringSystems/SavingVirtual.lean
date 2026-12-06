import CoveringSystems.SavingDivisors

namespace CoveringSystems.SavingLedger
open DivisorModel PrimeStage

private theorem load_mono (K : Nat) (b : PrimeStage) {d f : Nat} (le : d≤f) (n : Nat) :
    Geometric.finite K d b.prime b.u n≤Geometric.finite K f b.prime b.u n := by
  induction n generalizing d f with
  | zero => exact Rat.le_refl
  | succ n ih =>
    rw [Geometric.finite_step,Geometric.finite_step]
    have h:=Nat.mul_le_mul_right b.prime le; have H:=ih h
    apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt b.u_pos)
    split <;> split <;> grind only

private theorem virtual_col (K : Nat) (b : PrimeStage) {r s : Nat} (le : r≤s) (j : Nat) (ds : List Nat) :
    linearValue (fun d => localLoad K d b) (ds.map (·*r^j))≤linearValue (fun d => localLoad K d b) (ds.map (·*s^j)) := by
  simp only [linearValue,List.map_map,Function.comp_def]
  apply FixedLaw.sum_bound; intro d _
  exact load_mono K b (Nat.mul_le_mul_left d (Nat.pow_le_pow_left le j)) _

theorem virtual_local (K : Nat) (b : PrimeStage) {r s : Nat} (le : r≤s) (j : Nat) (ds : List Nat) :
    chargeDelta K r j b ds≤chargeDelta K s j b ds := by
  let f:=fun d => localLoad K d b
  let x:=linearValue f (extend r ds j)
  let y:=linearValue f (ds.map (·*r^(j+1)))
  have cmp (i : Nat) : linearValue f (extend r ds i)≤linearValue f (extend s ds i) := by
    induction i with
    | zero => exact Rat.le_refl
    | succ i ih =>
      have c:=virtual_col K b le (i+1) ds
      simp only [extend,linearValue,List.map_append,List.sum_append] at *; grind only
  have E:=charge_delta_lower K s j b ds x y (cmp j) (virtual_col K b le (j+1) ds)
  have non : 0≤y := weight_nonneg _ _ (fun d => load_nonneg K d b)
  have eq : linearValue f (extend r ds (j+1))=x+y := by simp only [x,y,extend,linearValue,List.map_append,List.sum_append]
  change Fibre.charge b.δ (linearValue f (extend r ds (j+1)))-Fibre.charge b.δ x≤_
  rw [eq,hinge_increment _ _ _ non]; exact E

theorem virtual_delta (K : Nat) {r s : Nat} (le : r≤s) (j : Nat) (bs : List PrimeStage) (ds : List Nat) :
    delta K r j bs ds≤delta K s j bs ds := by
  induction bs generalizing ds with
  | nil => exact Rat.le_refl
  | cons b bs ih =>
    rw [delta_step,delta_step]
    have L:=virtual_local K b le j ds
    have H:=mass_mono (law_positive b) (fun e => ih (extend b.prime ds e))
    grind only

end CoveringSystems.SavingLedger
