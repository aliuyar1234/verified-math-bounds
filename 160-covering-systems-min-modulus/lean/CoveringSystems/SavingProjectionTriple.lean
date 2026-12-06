import CoveringSystems.SavingProjectionPacked

namespace CoveringSystems.SavingLedger.Projection
open Census.Summary ProfileCell FarBand PackedLanes

def repeatUnits : Nat → Nat
  | 0 => 0
  | n+1 => 1+B*(B*(B*repeatUnits n))

def tripleWord (width : Nat) (f : Nat → Nat) := repeatUnits width*(f 0%B+B*(f 1%B+B*(f 2%B)))

private theorem repeat_encode (n : Nat) (f : Nat → Nat) :
    encode B (3*n) (fun i => f (i%3)%B)=tripleWord n f := by
  induction n with
  | zero => simp [encode,tripleWord,repeatUnits]
  | succ n ih =>
    rw [show 3*(n+1)=3*n+1+1+1 by omega,encode,encode,encode]
    change f 0%B+B*(f 1%B+B*(f 2%B+B*encode B (3*n) (fun i => f ((i+1+1+1)%3)%B)))=_
    have eq : (fun i => f ((i+1+1+1)%3)%B)=(fun i => f (i%3)%B) := by
      funext i; have rem : (i+1+1+1)%3=i%3 := by omega
      rw [rem]
    rw [eq,ih]
    simp only [tripleWord,repeatUnits,Nat.add_mul,Nat.one_mul,Nat.mul_add]; grind only

theorem triple_lane {n i j : Nat} (f : Nat → Nat) (idx : i<n) (layer : j<3) :
    lane (tripleWord n f) (3*i+j)=f j%B := by
  unfold lane; rw [←repeat_encode,digit_encode (by decide : 0<B) (by omega) (fun k _ => Nat.mod_lt _ (by decide))]
  rw [show (3*i+j)%3=j by omega]

theorem triple_exits {g : Grid} {broad : Columns} {f : Nat → Nat → Nat} {n limit : Nat}
    (ok : rangeOK (fun h => rangeOK (fun j => decide (f h j≤(broadCell g broad h).jet 0 j)) 0 3) 0 (limit+1)=true) :
    rangeOK (exitTest g broad (fun h => tripleWord n (f h)) n) 0 (limit+1)=true := by
  apply List.all_eq_true.mpr; intro h hh
  have within:= (List.mem_range'_1.mp hh).2
  apply List.all_eq_true.mpr; intro i hi; have idx : i<n := by have := (List.mem_range'_1.mp hi).2; omega
  apply List.all_eq_true.mpr; intro j hj; have layer : j<3 := by have := (List.mem_range'_1.mp hj).2; omega
  apply decide_eq_true; rw [triple_lane _ idx layer]
  exact Nat.le_trans (Nat.mod_le ..) (of_decide_eq_true (each (each ok h (by omega)) j layer))

end CoveringSystems.SavingLedger.Projection
