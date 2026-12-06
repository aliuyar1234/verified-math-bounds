import CoveringSystems.SavingPrimeSchedule
import CoveringSystems.SavingRound

namespace CoveringSystems.SavingLedger.ProfileCell
open DivisorModel PrimeStage RoughStage Census.Summary

structure Cell where
  gain : Nat
  jet : Nat → Nat → Nat

def Valid (labels : Nat → Nat) (width : Nat) (bs : List PrimeStage) (ds : List Nat) (s : Cell) :=
  (s.gain:Rat)≤(W:Rat)*saving 13225 bs ds ∧
  ∀ i,i<width → ∀ j,j<3 → (s.jet i j:Rat)≤(W:Rat)*delta 13225 (labels i) j bs ds

def zero : Cell := ⟨0,fun _ _ => 0⟩

theorem zero_valid (lbl width bs ds) : Valid lbl width bs ds zero :=
  ⟨Rat.mul_nonneg Rat.natCast_nonneg (saving_nonneg ..),fun _ _ _ _ => Rat.mul_nonneg Rat.natCast_nonneg (delta_nonneg ..)⟩

def combine (x y : Cell) : Cell := ⟨max x.gain y.gain,fun i j => max (x.jet i j) (y.jet i j)⟩

theorem combine_valid {labels width bs ds x y} (l : Valid labels width bs ds x) (r : Valid labels width bs ds y) :
    Valid labels width bs ds (combine x y) := by
  constructor
  · rcases Nat.le_total x.gain y.gain with le|le
    · simpa only [combine,Nat.max_eq_right le] using r.1
    · simpa only [combine,Nat.max_eq_left le] using l.1
  · intro i idx j layer
    rcases Nat.le_total (x.jet i j) (y.jet i j) with le|le
    · simpa only [combine,Nat.max_eq_right le] using r.2 i idx j layer
    · simpa only [combine,Nat.max_eq_left le] using l.2 i idx j layer

def bounded (p h : Nat) (count : Nat → Nat) := (word p h (count (13224/p)) (count (13224/p^2)):Rat)/(W:Rat)

private theorem load_range (b : PrimeStage) (big : 29≤b.prime) (depth : 60≤b.depth) (ds : List Nat) (positive : ∀ t∈ds,0<t)
    (low high : Nat → Nat) (near : ∀ m,m<29^2 → low m≤upTo ds m ∧ upTo ds m≤high m) :
    bounded b.prime ds.length high≤linearValue (fun i => localLoad 13225 i b) ds ∧
    linearValue (fun i => localLoad 13225 i b) ds≤ideal b.prime ds.length (low (13224/b.prime)) (low (13224/b.prime^2)) := by
  have B:=Nat.div_le_div_left big (by decide : 0<29) (a:=13224)
  have C:=Nat.div_le_div_left (Nat.pow_le_pow_left big 2) (by decide : 0<29^2) (a:=13224)
  obtain ⟨l,h⟩:=near (13224/b.prime) (by omega)
  obtain ⟨u,v⟩:=near (13224/b.prime^2) (by omega)
  obtain ⟨L,U⟩:=bounds b big depth ds positive l u h v
  have nn : 0≤linearValue (fun i => localLoad 13225 i b) ds := weight_nonneg _ _ (fun d => load_nonneg ..)
  refine ⟨?_,U⟩
  apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<(W:Rat))
  rw [bounded,Rat.div_mul_cancel (by decide : (W:Rat)≠0),Rat.mul_comm (linearValue ..)]
  exact Rat.le_trans (word_bound big) (Rat.mul_le_mul_of_nonneg_left (show max 0 (lower b.prime ds.length _ _)≤_ by grind) Rat.natCast_nonneg)

def gainCost (p a h k rank : Nat) (low high : Nat → Nat) (child : Nat → Cell) :=
  let c:=rounded p ((a:Rat)/10000) (bounded p h high) (ideal p h (low (13224/p)) (low (13224/p^2)))
  step Core.D c (child 0).gain (positives p (fun e => (child e).gain) 0 k) (replyWord p ((child 0).jet rank))

def jetCost (p a h k : Nat) (labels high : Nat → Nat) (child : Nat → Cell) (v j : Nat) :=
  inc p a h (labels v) high j+FixedLaw.lower p a k (fun e => (child e).jet v j)

theorem one {a k width rank : Nat} (b : PrimeStage) (big : 29≤b.prime) (depth : 60≤b.depth) (rate : b.δ=(a:Rat)/10000)
    (cap : a≤5000) (short : k≤60) (ds : List Nat) (positive : ∀ t∈ds,0<t)
    (low high : Nat → Nat) (near : ∀ m,m<29^2 → low m≤upTo ds m ∧ upTo ds m≤high m)
    (labels : Nat → Nat) (lp : ∀ i,i<width → 0<labels i) (index : rank<width) (label : labels rank≤b.prime)
    (bs : List PrimeStage) (child : Nat → Cell) (children : ∀ e,e≤k → Valid labels width bs (extend b.prime ds e) (child e))
    (new : Cell) (gain : new.gain≤gainCost b.prime a ds.length k rank low high child)
    (jets : ∀ i,i<width → ∀ j,j<3 → new.jet i j≤jetCost b.prime a ds.length k labels high child i j) :
    Valid labels width (b::bs) ds new := by
  constructor
  · obtain ⟨L,U⟩:=load_range b big depth ds positive low high near
    let l:=bounded b.prime ds.length high;let u:=ideal b.prime ds.length (low (13224/b.prime)) (low (13224/b.prime^2))
    have values (j : Nat) (hj : j<3) : ((child 0).jet rank j:Rat)≤(W:Rat)*delta 13225 b.prime j bs ds :=
      Rat.le_trans ((children 0 (Nat.zero_le _)).2 rank index j hj)
        (Rat.mul_le_mul_of_nonneg_left (virtual_delta 13225 label j bs ds) Rat.natCast_nonneg)
    exact gain_at b bs ds (k:=k) (by omega) (by omega) (rounded b.prime b.δ l u) L U (rounded_valid b l u)
      (fun e => (child e).gain) ((child 0).jet rank) (fun e he => (children e he).1) values (by simpa only [gainCost,←rate] using gain)
  · intro i idx j hj
    have H:=increment_bound b big depth ds positive high (fun m hm => (near m hm).2) (labels i) j (lp i idx)
    have L:=Rat.le_trans (increment_word b big cap rate ds.length (labels i) high j) (Rat.mul_le_mul_of_nonneg_left H (Rat.natCast_nonneg (a:=W)))
    have T:=delta_row 13225 (labels i) j b bs ds cap rate (by omega : k≤b.depth+1) L
      (fun e => (child e).jet i j) (fun e he => (children e (Nat.le_of_lt he)).2 i idx j hj)
    exact Rat.le_trans (Rat.natCast_le_natCast.mpr (jets i idx j hj)) T

end CoveringSystems.SavingLedger.ProfileCell
