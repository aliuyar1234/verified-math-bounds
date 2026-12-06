import CoveringSystems.CensusTree

namespace CoveringSystems.Census
open Rough DivisorModel PrimeStage

def room (p a : Nat) (ds : List Nat) := a*den p-δScale*load p ds
def loss (p a : Nat) (ds : List Nat) := min (δScale*excluded p ds) (room p a ds)

theorem loss_balance {p : Nat} (hp : 1≤p) (a : Nat) (ds : List Nat) :
    clipped p a ds+loss p a ds=δScale*excluded p ds := by
  have E := congrArg (δScale*·) (load_add_excluded hp ds)
  rw [Nat.mul_add] at E
  unfold loss room clipped hinge; omega

private theorem load_order {ds es : List Nat} (sub : ds.Sublist es) (p : Nat) : load p ds≤load p es := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons d _ ih => simp only [load,List.map_cons,List.sum_cons] at ih ⊢; omega
  | cons_cons d _ ih => simp only [load,List.map_cons,List.sum_cons] at ih ⊢; omega

theorem room_order {ds es : List Nat} (sub : ds.Sublist es) (p a : Nat) : room p a es≤room p a ds :=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (load_order sub p)) _

theorem later_room (bs : List PrimeStage) (p a : Nat) (ds : List Nat) :
    expectation bs (fun xs => (loss p a xs:Rat)) ds ≤ (room p a ds:Rat) := by
  induction bs generalizing ds with
  | nil => exact Rat.natCast_le_natCast.mpr (Nat.min_le_right ..)
  | cons b bs ih =>
    rw [expectation_step]
    have bound (e : Nat) := Rat.le_trans (ih (extend b.prime ds e))
      (Rat.natCast_le_natCast.mpr (room_order (sublist_extend ds b.prime e) p a))
    have L := mass_mono (law_positive b) bound
    have Z := mass_mul_right (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun _ => 1) (room p a ds:Rat)
    simp only [Rat.one_mul,Exponent.law_total] at Z; rwa [Z] at L

theorem longer {i j : Nat} (le : i≤j) (q : Nat) (ds : List Nat) :
    (extend q ds i).Sublist (extend q ds j) := by
  induction le with
  | refl => exact List.Sublist.refl _
  | step _ ih => exact ih.trans (List.sublist_append_left ..)

def extra (p a q : Nat) (ds : List Nat) :=
  ((List.range 15).takeWhile fun j => decide (0<room p a (extend q ds (j+1)))).length

def correction (p a : Nat) : List PrimeStage → List Nat → Rat
  | [], ds => (loss p a ds:Rat)
  | b::bs, ds =>
    if room p a ds=0 then 0 else
    let k := extra p a b.prime ds+1
    let child := extend b.prime ds
    let residual := room p a (child k)
    ((List.range k).map (fun e => Exponent.atom b.u (Fibre.cap b.δ) e*correction p a bs (child e))).sum+
      Fibre.cap b.δ*b.u^k*(residual:Rat)

theorem correction_sound (p a : Nat) (bs : List PrimeStage) (ds : List Nat)
    (depth : ∀ b∈bs,15≤b.depth) :
    expectation bs (fun xs => (loss p a xs:Rat)) ds≤correction p a bs ds := by
  induction bs generalizing ds with
  | nil => exact Rat.le_refl
  | cons b bs ih =>
    rw [correction]
    split
    · rename_i h; have := later_room (b::bs) p a ds; rwa [h] at this
    · let j := extra p a b.prime ds
      let k := j+1
      let child := extend b.prime ds
      let f (e : Nat) := if e<k then correction p a bs (child e) else (room p a (child k):Rat)
      have small : j≤15 := by
        have h := (List.takeWhile_sublist (l:=List.range 15) (fun e => decide (0<room p a (child (e+1))))).length_le
        simpa [j,extra,child] using h
      have major (e : Nat) : expectation bs (fun xs => (loss p a xs:Rat)) (child e) ≤ f (min e k) := by
        by_cases he : e<k
        · simp only [f,Nat.min_eq_left (Nat.le_of_lt he),ite_eq_left he]
          exact ih _ (fun x hx => depth x (by simp [hx]))
        · have le : k≤e := by omega
          simp only [f,Nat.min_eq_right le,Nat.lt_irrefl,ite_false]
          exact Rat.le_trans (later_room bs p a (child e))
            (Rat.natCast_le_natCast.mpr (room_order (longer le b.prime ds) p a))
      rw [expectation_step]
      have upper := mass_mono (law_positive b) major
      rw [FixedLaw.folded_mean b (Nat.le_trans small (depth b (by simp))) f] at upper
      apply Rat.le_trans upper
      have term (e : Nat) (he : e∈List.range k) : f e=correction p a bs (child e) := ite_eq_left (List.mem_range.mp he)
      have eq := List.map_congr_left (fun e he => congrArg (Exponent.atom b.u (Fibre.cap b.δ) e*·) (term e he))
      change _ ≤ ((List.range k).map (fun e => Exponent.atom b.u (Fibre.cap b.δ) e*correction p a bs (child e))).sum+_
      rw [eq,show f (j+1)=(room p a (child k):Rat) from ite_eq_right (Nat.lt_irrefl k)]; exact Rat.le_refl

def removedColumn (p d : Nat) : Rat :=
  ((δScale*(p-1)*(p*(if d*p<cutoff then 1 else 0)+(if d*p^2<cutoff then 1 else 0)):Nat):Rat)

private theorem linear_removed (p : Nat) (ds : List Nat) :
    linearValue (removedColumn p) ds=(δScale*excluded p ds:Nat) := by
  induction ds with
  | nil => simp [linearValue,excluded,count]
  | cons d ds ih =>
    simp only [linearValue,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [removedColumn,excluded,count,List.countP_cons]
    by_cases h : d*p<cutoff <;> by_cases k : d*p^2<cutoff <;> simp [h,k,Nat.mul_add] <;> grind only

def paid (pre : List PrimeStage) (p a : Nat) :=
  (divisorFold (cutoff/p+1) (removedColumn p) pre 1-correction p a pre [1])/
    (((10000-a)*den p:Nat):Rat)*(StrikeGrid.scale:Rat)

def afterLoss (pre : List PrimeStage) (p a : Nat) (upper : Rat) :=
  (divisorFold (cutoff/p+1) (removedColumn p) pre 1-upper)/
    (((10000-a)*den p:Nat):Rat)*(StrikeGrid.scale:Rat)

theorem credit_afterLoss (pre : List PrimeStage) {p a : Nat} (hp : 1<p) (ha : a≤5000)
    (depth : ∀ b∈pre,15≤b.depth) (upper : Rat)
    (corr : expectation pre (fun ds => (loss p a ds:Rat)) [1]≤upper) :
    afterLoss pre p a upper≤StrikeGrid.credit pre p a*(StrikeGrid.scale:Rat) := by
  have limit : cutoff/p+1≤13225 := by
    have h := Nat.div_lt_self (by decide : 0<cutoff) hp; unfold cutoff at h ⊢; omega
  have support (d : Nat) (hd : cutoff/p+1≤d) : removedColumn p d=0 := by
    have h : cutoff<d*p := (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
    have h' : cutoff<d*p^2 := Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left p (show 1≤p by omega); simpa [Nat.pow_two] using this))
    simp [removedColumn,Nat.not_lt.mpr (Nat.le_of_lt h),Nat.not_lt.mpr (Nat.le_of_lt h')]
  have linear := divisorFold_exact pre (removedColumn p) limit support (fun b hb => by have := depth b hb; omega) [1] (by simp)
  have f (ds : List Nat) : (Rough.clipped p a ds:Rat)+(loss p a ds:Rat)=linearValue (removedColumn p) ds := by
    rw [← Rat.natCast_add,loss_balance (by omega),linear_removed]
  have add := expectation_add pre (fun ds => (Rough.clipped p a ds:Rat)) (fun ds => (loss p a ds:Rat)) [1]
  rw [show (fun ds : List Nat => (Rough.clipped p a ds:Rat)+(loss p a ds:Rat))=linearValue (removedColumn p) from funext f,
      linear] at add
  simp only [linearValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero] at add
  have bound : divisorFold (cutoff/p+1) (removedColumn p) pre 1-upper ≤
      expectation pre (fun ds => (Rough.clipped p a ds:Rat)) [1] := by grind only
  have dpos : 0<(10000-a)*den p := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  exact Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right bound (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr dpos))))
    (Rat.natCast_nonneg (a:=StrikeGrid.scale))

theorem paid_sound (pre : List PrimeStage) {p a : Nat} (hp : 1<p) (ha : a≤5000)
    (depth : ∀ b∈pre,15≤b.depth) : paid pre p a≤StrikeGrid.credit pre p a*(StrikeGrid.scale:Rat) :=
  credit_afterLoss pre hp ha depth _ (correction_sound p a pre [1] depth)

theorem correction_reset (H p a : Nat) (pre : List PrimeStage) (ds : List Nat) :
    correction p a (pre.map (Early.resetDepth H)) ds=correction p a pre ds := by
  induction pre generalizing ds with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons,correction,ih]; rfl

theorem paid_reset (H p a : Nat) (pre : List PrimeStage) :
    paid (pre.map (Early.resetDepth H)) p a=paid pre p a := by rw [paid,Early.fold_reset,correction_reset]; rfl

end CoveringSystems.Census
