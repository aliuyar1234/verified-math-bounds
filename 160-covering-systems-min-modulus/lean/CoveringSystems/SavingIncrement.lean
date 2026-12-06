import CoveringSystems.SavingDifference

namespace CoveringSystems.SavingLedger
open DivisorModel PrimeStage

private theorem finite_increasing (K p : Nat) (u : Rat) (non : 0≤u) {d f : Nat} (le : d≤f) (n : Nat) :
    Geometric.finite K d p u n≤Geometric.finite K f p u n := by
  induction n generalizing d f with
  | zero => exact Rat.le_refl
  | succ n ih =>
    rw [Geometric.finite_step,Geometric.finite_step]
    have h := Nat.mul_le_mul_right p le
    have H := ih h
    apply Rat.mul_le_mul_of_nonneg_left _ non
    split <;> split <;> grind only

theorem linear_sublist (f : Nat → Rat) (positive : ∀ i,0≤f i) {xs ys} (sub : xs.Sublist ys) :
    linearValue f xs≤linearValue f ys := by
  induction sub with
  | slnil => exact Rat.le_refl
  | cons a _ ih => have h := positive a; simp only [linearValue,List.map_cons,List.sum_cons] at *; grind only
  | cons_cons a _ ih => simp only [linearValue,List.map_cons,List.sum_cons] at *; grind only

private theorem delta_exact (K r j : Nat) (b : PrimeStage) (ds : List Nat) :
    let f := fun d => localLoad K d b
    let x := linearValue f (extend r ds j)
    let y := linearValue f (ds.map (·*r^(j+1)))
    chargeDelta K r j b ds=Fibre.cap b.δ*min y (max 0 (x+y-b.δ)) := by
  let f := fun d => localLoad K d b
  let vs := ds.map (·*r^(j+1))
  have pos : 0≤linearValue f vs := weight_nonneg _ _ (fun _ => load_nonneg ..)
  change Fibre.charge b.δ (linearValue f (extend r ds j++vs))-Fibre.charge b.δ (linearValue f (extend r ds j))=_
  have append : linearValue f (extend r ds j++vs)=linearValue f (extend r ds j)+linearValue f vs := by
    simp only [linearValue,List.map_append,List.sum_append]
  rw [append,hinge_increment _ _ _ pos]

theorem charge_delta_index (K r j : Nat) (hr : 0<r) (b : PrimeStage) (ds : List Nat) :
    chargeDelta K r j b ds≤chargeDelta K r (j+1) b ds := by
  let f := fun d => localLoad K d b
  have B := linear_sublist f (fun d => load_nonneg K d b)
      (List.sublist_append_left (extend r ds j) (ds.map (·*r^(j+1))))
  have A : linearValue f (ds.map (·*r^(j+1)))≤linearValue f (ds.map (·*r^(j+2))) := by
    simp only [linearValue,List.map_map,Function.comp_def]
    apply FixedLaw.sum_bound; intro d _
    exact finite_increasing K b.prime b.u (Rat.le_of_lt b.u_pos)
      (Nat.mul_le_mul_left d (Nat.pow_le_pow_right hr (Nat.le_succ _))) _
  have E := charge_delta_lower K r (j+1) b ds _ _ B A
  rw [delta_exact K r j b ds]; exact E

theorem delta_increasing (K r j : Nat) (hr : 0<r) (bs : List PrimeStage) (ds : List Nat) :
    delta K r j bs ds≤delta K r (j+1) bs ds := by
  induction bs generalizing ds with
  | nil => exact Rat.le_refl
  | cons b bs ih =>
    rw [delta_step,delta_step]
    have M := mass_mono (law_positive b) (fun e => ih (extend b.prime ds e))
    have L := charge_delta_index K r j hr b ds
    grind only

theorem delta_persists (K r j : Nat) (bs rest : List PrimeStage) (ds : List Nat) :
    delta K r j bs ds≤delta K r j (bs++rest) ds := by
  induction bs generalizing ds with
  | nil => simpa [delta,scalarCost,Rat.sub_self] using delta_nonneg K r j rest ds
  | cons b bs ih =>
    rw [List.cons_append,delta_step,delta_step]
    have M := mass_mono (law_positive b) (fun e => ih (extend b.prime ds e)); grind only

theorem response_prefix {K : Nat} (b : PrimeStage) (bs rest : List PrimeStage) (ds : List Nat)
    {k : Nat} (depth : k≤b.depth+1) (r : Nat → Rat)
    (bounds : ∀ i,i<k → r i≤delta K b.prime i bs ds) :
    ((List.range k).map (fun i => b.u^(i+1)*r i)).sum ≤
      b.u*(mass (Exponent.positiveLaw b.u b.depth)
        (fun v => scalarCost K (bs++rest) (extend b.prime ds v))-scalarCost K (bs++rest) ds) :=
  geometric_response K b _ ds depth r (fun i hi => Rat.le_trans (bounds i hi) (delta_persists ..))

end CoveringSystems.SavingLedger
