import CoveringSystems.SavingIntervalQueries

namespace CoveringSystems.SavingLedger.Projection
open DivisorModel RoughStage Census.Summary FarBand ProfileCell

structure Layout where
  size : Nat
  atIndex : Nat → Nat
  place : Nat → Nat

def Layout.seen (l : Layout) (m : Nat) := decide (l.place m<l.size ∧ l.atIndex (l.place m)=m)

structure Shape where
  low : Nat → Nat
  high : Nat → Nat
  fromP : Nat
  toP : Nat
  next : Bool → Nat

structure Table where
  shapes : Nat → Shape
  count : Nat
  which : Nat → Nat
  height : Nat → Nat
  next : Nat → Nat → Nat
  price : Nat → Cell

def State (l : Layout) (t : Table) (i : Nat) (ds : List Nat) :=
  TrackedRange l.seen (t.shapes (t.which i)).low (t.shapes (t.which i)).high (t.height i) ds

def Valid (labels : Nat → Nat) (width : Nat) (bs : List PrimeStage) (next : Nat) (l : Layout) (t : Table) :=
  ∀ i,i<t.count → ∀ ds,Regular next ds → State l t i ds → ProfileCell.Valid labels width bs ds (t.price i)

def shiftPrice (f : Nat → Nat) (hit : Bool) (m p : Nat) := f m+if hit then f (m/p) else 0

def shapeTest (p : Nat) (before after : Layout) (s dest : Shape) (hit : Bool) :=
  decide (0<s.fromP ∧ s.fromP≤p ∧ p≤s.toP) &&
  rangeOK (fun j => let m:=after.atIndex j
    decide (m<29^2) && before.seen m && before.seen (m/s.fromP) && before.seen (m/s.toP) &&
    decide (dest.low m≤shiftPrice s.low hit m s.toP ∧ shiftPrice s.high hit m s.fromP≤dest.high m)) 0 after.size

theorem after_shape {l after p s dest h ds e} (rough : 29≤p)
    (test : shapeTest p l after s dest (decide (e≠0))=true)
    (known : TrackedRange l.seen s.low s.high h ds) (pos : ∀ t∈ds,0<t) :
    TrackedRange after.seen dest.low dest.high (h*(e+1)) (extend p ds e) := by
  obtain ⟨header,all⟩:=Bool.and_eq_true_iff.mp test
  obtain ⟨positive,left,right⟩:=of_decide_eq_true header
  have item (m : Nat) (hit : after.seen m=true) := by
    obtain ⟨within,eq⟩:=of_decide_eq_true hit
    have A:=each all (after.place m) within
    dsimp only at A; rw [eq] at A
    rcases Bool.and_eq_true_iff.mp A with ⟨a,E⟩
    rcases Bool.and_eq_true_iff.mp a with ⟨a,D⟩
    rcases Bool.and_eq_true_iff.mp a with ⟨a,C⟩
    rcases Bool.and_eq_true_iff.mp a with ⟨A,B⟩
    exact And.intro (And.intro (of_decide_eq_true A) (And.intro B (And.intro C D))) (of_decide_eq_true E)
  have old:=known.advance pos rough positive left right after.seen (fun m hit => (item m hit).1) e
  apply old.relax; intro m hit; have X:=(item m hit).2
  by_cases zero : e=0
  · simpa [shiftPrice,zero] using X
  · simpa [shiftPrice,zero] using X

def childCell (g : Grid) (broad : Columns) (old new : Table) (i e : Nat) :=
  let ptr:=new.next i e
  if ptr=0 then broadCell g broad (new.height i*(e+1)) else old.price (ptr-1)

def linkTest (old new : Table) (i e : Nat) :=
  let ptr:=new.next i e
  ptr==0 || decide (ptr-1<old.count ∧ old.which (ptr-1)=(new.shapes (new.which i)).next (decide (e≠0)) ∧
    old.height (ptr-1)=new.height i*(e+1))

def cellTest (p a k width rank : Nat) (labels : Nat → Nat) (g : Grid) (broad now : Columns)
    (old new : Table) (i : Nat) :=
  let child:=childCell g broad old new i
  let s:=new.shapes (new.which i)
  let h:=new.height i
  let fallback:=broadCell g now h
  decide ((new.price i).gain≤max fallback.gain (natGain p a h k rank s.low s.high child)) &&
    rangeOK (fun v => rangeOK (fun j => decide ((new.price i).jet v j≤max (fallback.jet v j) (jetCost p a h k labels s.high child v j))) 0 3) 0 width

theorem one {p q a k width rank : Nat} (b : PrimeStage) (bp : b.prime=p) (prime : PrimeIndex.IsPrime p)
    (big : 29≤p) (depth : 60≤b.depth) (rate : b.δ=(a:Rat)/10000) (cap : a≤5000) (short : k≤60) (later : p<q)
    (labels : Nat → Nat) (wide : ∀ i,i<width → 29≤labels i) (rankFits : rank<width) (label : labels rank≤p)
    (l after : Layout) (queries : HasQueries p labels width l.seen) (bs : List PrimeStage) (g : Grid) (broad now : Columns)
    (univ : Broad.Valid g bs q broad) (here : Broad.Valid g (b::bs) p now) (old new : Table)
    (future : Valid labels width bs q after old)
    (geometry : ∀ i,i<new.count → ∀ e,e≤k → new.next i e≠0 →
      shapeTest p l after (new.shapes (new.which i)) (old.shapes ((new.shapes (new.which i)).next (decide (e≠0)))) (decide (e≠0))=true)
    (links : ∀ i,i<new.count → ∀ e,e≤k → linkTest old new i e=true)
    (prices : rangeOK (cellTest p a k width rank labels g broad now old new) 0 new.count=true) :
    Valid labels width (b::bs) p l new := by
  subst p; intro i idx ds reg state
  let h:=new.height i;let s:=new.shapes (new.which i);let child:=childCell g broad old new i
  have children (e : Nat) (bound : e≤k) : ProfileCell.Valid labels width bs (extend b.prime ds e) (child e) := by
    have R:=(reg.extend prime e).weaken (by omega : b.prime+1≤q)
    change ProfileCell.Valid _ _ _ _ (if new.next i e=0 then _ else _)
    split
    · have X:=broad_valid univ labels width wide _ R; rwa [length_extend,state.1] at X
    · rename_i keep; have facts:=of_decide_eq_true ((Bool.or_eq_true_iff.mp (links i idx e bound)).resolve_left (by simp [keep]))
      obtain ⟨within,which,ht⟩:=facts
      apply future _ within _ R
      change TrackedRange _ _ _ _ _
      rw [which,ht]
      exact after_shape big (geometry i idx e bound keep) state reg.positive
  let computed : Cell:=⟨natGain b.prime a h k rank s.low s.high child,fun v j => jetCost b.prime a h k labels s.high child v j⟩
  have good : ProfileCell.Valid labels width (b::bs) ds computed :=
    interval_step b big depth rate cap short ds reg.positive s.low s.high state labels
      (fun i hi => by have := wide i hi; omega) rankFits label queries bs child children computed (Nat.le_refl _) (fun _ _ _ _ => Nat.le_refl _)
  have fallback:=broad_valid here labels width wide ds reg
  rw [state.1] at fallback
  have joined:=combine_valid fallback good
  obtain ⟨G,J⟩:=Bool.and_eq_true_iff.mp (each prices i idx)
  refine ⟨Rat.le_trans (Rat.natCast_le_natCast.mpr (of_decide_eq_true G)) joined.1,?_⟩
  intro v hv j hj
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr (of_decide_eq_true (each (each J v hv) j hj))) (joined.2 v hv j hj)

end CoveringSystems.SavingLedger.Projection
