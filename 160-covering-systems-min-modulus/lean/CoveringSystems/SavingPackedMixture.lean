import CoveringSystems.SavingPackedLanes

namespace CoveringSystems.SavingLedger.PackedLanes

abbrev B := 2^160
abbrev stop := 2^80
abbrev S := FixedLaw.scale

def lane (x i : Nat) := digit B x i

def totalWord (terms : List (Nat × Nat)) := (terms.map (fun t => t.1*t.2)).sum

def totalLane (terms : List (Nat × Nat)) (i : Nat) := (terms.map (fun t => t.1*lane t.2 i)).sum

def sized (n x : Nat) := fits 160 n stop x

def weight (terms : List (Nat × Nat)) := (terms.map Prod.fst).sum

private theorem word_eq {n x : Nat} (ok : sized n x=true) : encode B n (lane x)=x := encode_digits (by decide) (of_decide_eq_true ok).1

private theorem all_words {n : Nat} {terms : List (Nat × Nat)} (ok : ∀ t∈terms,sized n t.2=true) :
    encode B n (totalLane terms)=totalWord terms := by
  induction terms with
  | nil =>
    have z:=encode_mul B n 0 (fun _ => 0)
    change encode B n (fun _ => 0)=0
    simpa only [Nat.zero_mul] using z
  | cons t ts ih =>
    change encode B n (fun i => t.1*lane t.2 i+totalLane ts i)=t.1*t.2+totalWord ts
    rw [encode_add,encode_mul,word_eq (ok t (by simp)),ih (fun u hu => ok u (by simp [hu]))]

private theorem lane_bound {n : Nat} {terms : List (Nat × Nat)} (ok : ∀ t∈terms,sized n t.2=true) (i : Nat) (idx : i<n) :
    totalLane terms i≤weight terms*stop := by
  induction terms with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    change t.1*lane t.2 i+totalLane ts i≤(t.1+weight ts)*stop
    rw [Nat.add_mul]; apply Nat.add_le_add _ (ih (fun u hu => ok u (by simp [hu])))
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt (fits_bound (by decide) (by decide) idx (ok t (by simp))))

def checkMixture (n localRow newRow : Nat) (terms : List (Nat × Nat)) :=
  sized n localRow && sized n newRow && terms.all (fun t => sized n t.2) &&
  decide ((S+weight terms)*stop<2^159) && above 159 n (S*newRow) (S*localRow+totalWord terms)

theorem mixture_sound {n localRow newRow : Nat} {terms : List (Nat × Nat)} (ok : checkMixture n localRow newRow terms=true)
    (i : Nat) (idx : i<n) : lane newRow i≤lane localRow i+totalLane terms i/S := by
  obtain ⟨prior,test⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨prior,small⟩:=Bool.and_eq_true_iff.mp prior
  obtain ⟨prior,children⟩:=Bool.and_eq_true_iff.mp prior
  obtain ⟨ll,nn⟩:=Bool.and_eq_true_iff.mp prior
  have ss:=of_decide_eq_true small
  have cs:=List.all_eq_true.mp children
  have A:=word_eq ll;have C:=word_eq nn;have E:=all_words cs
  have lSize (j : Nat) (hj : j<n) : lane newRow j<stop := fits_bound (by decide) (by decide) hj nn
  have rSize (j : Nat) (hj : j<n) : lane localRow j<stop := fits_bound (by decide) (by decide) hj ll
  have encL : encode B n (fun j => S*lane newRow j)=S*newRow := by rw [encode_mul,C]
  have encR : encode B n (fun j => S*lane localRow j+totalLane terms j)=S*localRow+totalWord terms := by rw [encode_add,encode_mul,A,E]
  rw [←encL,←encR] at test
  have L (j : Nat) (hj : j<n) : S*lane newRow j<2^159 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt (lSize _ hj))) (by rw [Nat.add_mul] at ss; omega)
  have R (j : Nat) (hj : j<n) : S*lane localRow j+totalLane terms j<2^159 := by
    rw [Nat.add_mul] at ss
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_of_lt (rSize _ hj))) (lane_bound cs j hj)) ss
  have ord:=all_le L R test idx
  have F:=Nat.div_le_div_right (c:=S) ord
  have P : 0<S := by decide
  rwa [Nat.mul_div_cancel_left _ P,Nat.mul_add_div P] at F

end CoveringSystems.SavingLedger.PackedLanes
