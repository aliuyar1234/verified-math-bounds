import CoveringSystems.CensusEvolution

namespace CoveringSystems.Geometric
open DivisorModel Rough

def roughColumn (b : PrimeStage) (d : Nat) := (column b.prime d : Rat)/(den b.prime : Rat)

private theorem rough_next (b : PrimeStage) (hp : 29≤b.prime) {d : Nat} (hd : 0<d) :
    b.u*((if 13225 ≤ d*b.prime then 1 else 0)+roughColumn b (d*b.prime))=roughColumn b d := by
  let p := b.prime
  let D : Rat := den p
  have P : (p : Rat)*b.u=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (by dsimp [p]; omega)))
  have dpos : 0<D := Rat.natCast_pos.mpr (Nat.mul_pos (by dsimp [p]; omega) (Nat.pow_pos (by dsimp [p]; omega)))
  have N := congrArg (fun z : Nat => (z : Rat)) (rough_step_nat hd hp)
  by_cases h : 13225≤d*b.prime
  · rw [ite_eq_left h]; simp only [ite_eq_left h,Rat.natCast_mul,Rat.natCast_add] at N
    unfold roughColumn; simp only [Rat.div_def]
    exact normalize P (Rat.mul_inv_cancel _ (Rat.ne_of_gt dpos)) (by simpa using N)
  · rw [ite_eq_right h]; simp only [ite_eq_right h,Nat.zero_add,Rat.natCast_mul] at N
    unfold roughColumn; simp only [Rat.div_def]
    exact normalize P (Rat.mul_inv_cancel _ (Rat.ne_of_gt dpos)) (by simpa [Rat.zero_add] using N)

theorem rough_residual (b : PrimeStage) (hp : 29≤b.prime) {d : Nat} (hd : 0<d) (n : Nat) :
    finite 13225 d b.prime b.u n + b.u^n*roughColumn b (d*b.prime^n)=roughColumn b d := by
  induction n generalizing d with
  | zero => simp [finite,Rat.one_mul,Rat.zero_add]
  | succ n ih =>
    have H := ih (Nat.mul_pos hd (by omega : 0<b.prime))
    have L := rough_next b hp hd
    rw [finite_step,Rat.pow_succ]
    have eq : d*b.prime^(n+1)=d*b.prime*b.prime^n := by rw [Nat.pow_succ]; ac_rfl
    rw [eq]
    calc
      _ = b.u*((if 13225≤d*b.prime then 1 else 0)+
        (finite 13225 (d*b.prime) b.prime b.u n + b.u^n*roughColumn b (d*b.prime*b.prime^n))) := by grind only
      _ = _ := by rw [H,L]

private theorem full_value (b : PrimeStage) {z : Nat} (h : 13225 ≤ z*b.prime) :
    roughColumn b z=inverseGap b := by
  have hp := b.oneLt
  have ht := congrArg (fun n : Nat => (n : Rat)) (show b.prime-1+1=b.prime by omega)
  simp only [Rat.natCast_add,Rat.natCast_ofNat] at ht
  have g : ((b.prime-1 : Nat) : Rat)*inverseGap b=1 := by
    have e : ((b.prime-1 : Nat) : Rat)=(b.prime : Rat)-1 := by grind only
    rw [e,inverseGap]; exact Rat.mul_inv_cancel _ (by have := Rat.natCast_lt_natCast.mpr hp; grind)
  have dn : 0 < (den b.prime : Rat) := Rat.natCast_pos.mpr (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  unfold roughColumn; simp only [column, cutoff,ite_eq_left h]
  have eq : inverseGap b*(den b.prime : Rat)=((b.prime^2 : Nat) : Rat) := by
    unfold den; rw [Rat.natCast_mul,← Rat.mul_assoc,Rat.mul_comm (inverseGap b),g,Rat.one_mul]
  calc
    _ = (inverseGap b*(den b.prime : Rat))/(den b.prime : Rat) := congrArg (·/(den b.prime : Rat)) eq.symm
    _ = _ := Rat.mul_div_cancel (Rat.ne_of_gt dn)

theorem localLoad_exact (b : PrimeStage) (hp : 29≤b.prime) (depth : 1≤b.depth) {d : Nat} (hd : 0<d) :
    localLoad 13225 d b + b.u^(b.depth+1)*inverseGap b=roughColumn b d := by
  have big := Nat.mul_le_mul (Nat.mul_le_mul hd (Nat.le_trans (Nat.pow_le_pow_left hp 2)
    (Nat.pow_le_pow_right (by omega : 0<b.prime) (by omega : 2≤b.depth+1)))) hp
  have h : 13225 ≤ d*b.prime^(b.depth+1)*b.prime := by
    change 1*29^2*29 ≤ _ at big; omega
  have e := rough_residual b hp hd (b.depth+1)
  rwa [full_value b h] at e

theorem load_exact (b : PrimeStage) (hp : 29≤b.prime) (depth : 1≤b.depth) (ds : List Nat)
    (hd : ∀ d ∈ ds, 0<d) :
    linearValue (fun d => localLoad 13225 d b) ds + (ds.length : Rat)*(b.u^(b.depth+1)*inverseGap b) =
      (Rough.load b.prime ds : Rat)/(Rough.den b.prime : Rat) := by
  induction ds with
  | nil => simp [linearValue,load,Rat.zero_mul,Rat.zero_add,Rat.div_def]
  | cons d ds ih =>
    have H := ih (fun q hq => hd q (by simp [hq]))
    have L := localLoad_exact b hp depth (hd d (by simp))
    unfold roughColumn at L
    simp only [linearValue,load,List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,
      Rat.natCast_ofNat,Rat.div_def] at H L ⊢
    grind only

end CoveringSystems.Geometric
