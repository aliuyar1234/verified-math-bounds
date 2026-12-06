import CoveringSystems.SavingProjectionSchedule

namespace CoveringSystems.SavingLedger.Projection
open DivisorModel RoughStage Census.Summary FarBand ProfileCell PackedLanes

def packedChild (oldWord exitWord : Nat → Nat) (new : Table) (i e : Nat) : Packed :=
  let v:=new.next i e
  ⟨0,if v=0 then exitWord (new.height i*(e+1)) else oldWord (v-1)⟩

def exitTest (g : Grid) (broad : Columns) (exitWord : Nat → Nat) (width h : Nat) :=
  rangeOK (fun v => rangeOK (fun j => decide (lane (exitWord h) (3*v+j)≤(broadCell g broad h).jet v j)) 0 3) 0 width

def splitTest (p a k width rank : Nat) (labels : Nat → Nat) (g : Grid) (broad now : Columns)
    (old new : Table) (oldWord exitWord src reduced : Nat → Nat) (i : Nat) :=
  let h:=new.height i;let s:=new.shapes (new.which i)
  let child:=childCell g broad old new i
  let common:=broadCell g now h
  decide ((new.price i).gain≤max common.gain (natGain p a h k rank s.low s.high child)) &&
    checkSource p a h width labels s.high (src i) &&
    checkMixture (3*width) (src i) (reduced i) (atomTerms p a k (packedChild oldWord exitWord new i)) &&
    rangeOK (fun v => rangeOK (fun j => decide ((new.price i).jet v j≤max (common.jet v j) (lane (reduced i) (3*v+j)))) 0 3) 0 width

private theorem sum_bound_nat (xs : List Nat) (f g : Nat → Nat) (le : ∀ i∈xs,f i≤g i) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (le _ (by simp)) (ih (fun i h => le i (by simp [h])))

theorem split_sound {p a k width rank labels g broad now old new oldWord exitWord src reduced lim}
    (packed : ∀ i v j,lane (oldWord i) (3*v+j)=(old.price i).jet v j)
    (lengths : ∀ i,i<new.count → new.height i*(k+1)≤lim)
    (exits : rangeOK (exitTest g broad exitWord width) 0 (lim+1)=true)
    (proof : rangeOK (splitTest p a k width rank labels g broad now old new oldWord exitWord src reduced) 0 new.count=true) :
    rangeOK (cellTest p a k width rank labels g broad now old new) 0 new.count=true := by
  apply List.all_eq_true.mpr; intro i member
  have within : i<new.count := by have := (List.mem_range'_1.mp member).2; omega
  obtain ⟨part,merge⟩:=Bool.and_eq_true_iff.mp (each proof i within)
  obtain ⟨part,bulk⟩:=Bool.and_eq_true_iff.mp part
  obtain ⟨gain,localSource⟩:=Bool.and_eq_true_iff.mp part
  apply Bool.and_eq_true_iff.mpr; refine ⟨gain,List.all_eq_true.mpr ?_⟩
  intro v hv; have iv : v<width := by have := (List.mem_range'_1.mp hv).2; omega
  apply List.all_eq_true.mpr; intro j hj; have ij : j<3 := by have := (List.mem_range'_1.mp hj).2; omega
  let paid:=packedChild oldWord exitWord new i;let actual:=childCell g broad old new i
  have compare (e : Nat) (small : e<k) : (paid e).cell.jet v j≤(actual e).jet v j := by
    change lane (if new.next i e=0 then _ else _) (3*v+j)≤(if new.next i e=0 then broadCell g broad (new.height i*(e+1)) else old.price (new.next i e-1)).jet v j
    by_cases zero : new.next i e=0
    · simp only [ite_eq_left zero]
      have h:=Nat.mul_le_mul_left (new.height i) (show e+1≤k+1 by omega)
      exact of_decide_eq_true (each (each (each exits (new.height i*(e+1)) (by have := lengths i within; omega)) v iv) j ij)
    · simp only [ite_eq_right zero]; exact Nat.le_of_eq (packed ..)
  have summ:=sum_bound_nat (List.range k) (fun e => FixedLaw.probability p a e*(paid e).cell.jet v j)
    (fun e => FixedLaw.probability p a e*(actual e).jet v j) (fun e he => Nat.mul_le_mul_left _ (compare e (List.mem_range.mp he)))
  have inc:=packed_jets (new:=⟨0,reduced i⟩) localSource bulk v iv j ij
  have better : (⟨0,reduced i⟩:Packed).cell.jet v j≤jetCost p a (new.height i) k labels (new.shapes (new.which i)).high actual v j :=
    Nat.le_trans inc (Nat.add_le_add_left (Nat.div_le_div_right summ) _)
  have out:=of_decide_eq_true (each (each merge v iv) j ij)
  apply decide_eq_true; apply Nat.le_trans out
  apply Nat.max_le.mpr; exact ⟨Nat.le_max_left ..,Nat.le_trans better (Nat.le_max_right ..)⟩

end CoveringSystems.SavingLedger.Projection
