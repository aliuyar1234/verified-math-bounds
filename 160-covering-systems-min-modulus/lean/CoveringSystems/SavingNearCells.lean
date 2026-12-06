import CoveringSystems.SavingProfileState
import CoveringSystems.SavingMiddleCells

namespace CoveringSystems.SavingLedger.NearCell
open DivisorModel RoughStage Census.Summary FarBand ProfileCell

structure Basis where
  height : Nat
  count : Nat → Nat

def Basis.Matches (b : Basis) (cut : Nat) (base : List Nat) := Known b.count cut b.height base

structure Past where
  keys : List Nat
  highest : Nat
  size : Nat
  hits : Nat → Nat

structure Past.Good (s : Past) : Prop where
  ordered : s.keys.Pairwise (·≤·)
  positive : ∀ q∈s.keys,0<q
  high : ∀ q∈s.keys,q≤s.highest
  checked : rangeOK (hitTest s.hits s.size) 0 (s.size+1)=true

def lower (s : Past) (b : Basis) (w : Nat) (mask : Option (List Nat)) (m : Nat) :=
  match mask with
  | none => lowerCount b.count s.highest w m
  | some keys => maskCount b.count keys m

def upper (s : Past) (b : Basis) (w : Nat) (mask : Option (List Nat)) (m : Nat) :=
  match mask with
  | none => b.count m+firstCount b.count m (s.hits w) s.keys
  | some keys => maskCount b.count keys m

private theorem mapped_counts (f g : Nat → Nat) {m : Nat} (agree : ∀ j,j≤m → f j=g j) (xs : List Nat) :
    xs.map (fun q => f (m/q))=xs.map (fun q => g (m/q)) := List.map_congr_left (fun q _ => agree _ (Nat.div_le_self m q))

private theorem counts {s : Past} (good : s.Good) {b : Basis} {cut w base mask ds} (basis : b.Matches cut base)
    (state : ProfileState base s.keys cut w mask ds) (pos : ∀ t∈base,0<t) (within : w≤s.size) {m : Nat} (small : m<29^2) (seen : m≤cut) :
    lower s b w mask m≤upTo ds m ∧ upTo ds m≤upper s b w mask m := by
  have atBase (j : Nat) (le : j≤m) := basis.2 j (Nat.le_trans le seen)
  have main:=atBase m (Nat.le_refl _)
  cases mask with
  | some ks =>
    have exactCount:=state.masked pos m small seen
    unfold maskCount at exactCount; rw [main,mapped_counts _ _ atBase ks] at exactCount
    change maskCount b.count ks m≤_ ∧ _≤maskCount b.count ks m; exact ⟨Nat.le_of_eq exactCount.symm,Nat.le_of_eq exactCount⟩
  | none =>
    have B:=state.bounds pos good.ordered good.positive good.high s.hits good.checked within m small
    obtain ⟨l,u⟩:=B
    unfold lowerCount at l; unfold firstCount at u
    rw [main,atBase _ (Nat.div_le_self ..)] at l
    rw [main,mapped_counts _ _ atBase (s.keys.take (s.hits w))] at u
    exact ⟨l,u⟩

def Valid (labels : Nat → Nat) (width : Nat) (bs : List PrimeStage) (next cut : Nat) (s : Past) (b : Basis)
    (w : Nat) (mask : Option (List Nat)) (v : Cell) :=
  ∀ base,b.Matches cut base → (∀ d∈base,0<d) → ∀ ds,Regular next ds → ProfileState base s.keys cut w mask ds →
    ProfileCell.Valid labels width bs ds v

theorem weakenMask {labels width bs next cut s b w mask v} (all : Valid labels width bs next cut s b w none v) :
    Valid labels width bs next cut s b w mask v := fun base matchBase pos ds reg st => all base matchBase pos ds reg st.forget

theorem joinValid {labels width bs next cut s b w mask x y} (l : Valid labels width bs next cut s b w mask x)
    (r : Valid labels width bs next cut s b w mask y) : Valid labels width bs next cut s b w mask (combine x y) :=
  fun base matchBase pos ds reg st => combine_valid (l base matchBase pos ds reg st) (r base matchBase pos ds reg st)

theorem fromBroad {labels width bs next cut s b w mask g row} (all : Broad.Valid g bs next row)
    (wide : ∀ i,i<width → 29≤labels i) : Valid labels width bs next cut s b w mask (broadCell g row (b.height*w)) := by
  intro base matchBase pos ds reg state
  rw [←matchBase.1,←state.height]; exact broad_valid all labels width wide ds reg

theorem one {p q a k width rank cut nextCut : Nat} (stage : PrimeStage) (bp : stage.prime=p) (prime : PrimeIndex.IsPrime p) (big : 29≤p)
    (depth : 60≤stage.depth) (rate : stage.δ=(a:Rat)/10000) (cap : a≤5000) (short : k≤60) (later : p<q)
    (enough : 13224/p≤cut) (smaller : nextCut≤cut) (labels : Nat → Nat) (positive : ∀ i,i<width → 0<labels i)
    (rankFits : rank<width) (below : labels rank≤p) (s following : Past) (good : s.Good) (past : following.keys=s.keys++[p])
    (b : Basis) (w : Nat) (inRange : w≤s.size) (mask : Option (List Nat)) (bs : List PrimeStage) (child : Nat → Cell)
    (next : ∀ e,e≤k → Valid labels width bs q nextCut following b (w*(e+1)) (mask.map (nextMask nextCut p e)) (child e))
    (new : Cell) (gain : new.gain≤gainCost p a (b.height*w) k rank (lower s b w mask) (upper s b w mask) child)
    (jets : ∀ i,i<width → ∀ j,j<3 → new.jet i j≤jetCost p a (b.height*w) k labels (upper s b w mask) child i j) :
    Valid labels width (stage::bs) p cut s b w mask new := by
  subst p; intro base matchBase pos ds reg state
  have size : ds.length=b.height*w := state.height.trans (congrArg (·*w) matchBase.1)
  have facts (e : Nat) (he : e≤k) := next e he base (Known.restrict matchBase smaller) pos (extend stage.prime ds e)
    ((reg.extend prime e).weaken (by omega)) (by rw [past]; exact state.child smaller big e)
  have M:=Nat.div_le_div_left big (by decide : 0<29) (a:=13224)
  apply window stage big depth rate cap short ds reg.positive (lower s b w mask) (upper s b w mask)
    (fun m le => counts good matchBase state pos inRange (by omega) (by omega)) labels positive rankFits below bs child facts new
  · rwa [size]
  · intro i idx j layer; rw [size]; exact jets i idx j layer

end CoveringSystems.SavingLedger.NearCell
