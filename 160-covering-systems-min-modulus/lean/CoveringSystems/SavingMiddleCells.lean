import CoveringSystems.SavingProfileWindow
import CoveringSystems.SavingIntegerRates

namespace CoveringSystems.SavingLedger.MiddleCell
open DivisorModel RoughStage Census.Summary FarBand ProfileCell

abbrev labels : Nat → Nat := fun _ => 29

structure Table where
  size : Nat
  active : Nat → Bool
  row : Nat → Cell

def Valid (count : Nat → Nat) (cut : Nat) (bs : List PrimeStage) (next : Nat) (t : Table) :=
  ∀ h,h≤t.size → t.active h=true → ∀ ds,Regular next ds → Known count cut h ds → ProfileCell.Valid labels 1 bs ds (t.row h)

def lookup (g : Grid) (broad : Columns) (old : Table) (h : Nat) : Cell :=
  let coarse:=broadCell g broad h
  if h≤old.size ∧ old.active h=true then combine (old.row h) coarse else coarse

private theorem lookup_valid {g : Grid} {broad : Columns} {old : Table} {bs : List PrimeStage} {next cut h : Nat}
    {count : Nat → Nat} (univ : Broad.Valid g bs next broad) (V : Valid count cut bs next old)
    (ds : List Nat) (reg : Regular next ds) (known : Known count cut h ds) : ProfileCell.Valid labels 1 bs ds (lookup g broad old h) := by
  have B:=broad_valid univ labels 1 (fun _ _ => Nat.le_refl _) ds reg
  rw [known.1] at B
  unfold lookup; dsimp only; split
  · rename_i hit; exact combine_valid (V h hit.1 hit.2 ds reg known) B
  · exact B

def check (p a k : Nat) (count : Nat → Nat) (g : Grid) (broad : Columns) (old new : Table) (h : Nat) :=
  let child:=fun e => lookup g broad old (h*(e+1))
  !new.active h || (decide ((new.row h).gain≤gainCost p a h k 0 count count child) &&
    rangeOK (fun j => decide ((new.row h).jet 0 j≤jetCost p a h k labels count child 0 j)) 0 3)

/-- The projections at consecutive stages may use different numbers of low divisors. -/
theorem one {p q a k oldCut cut : Nat} (b : PrimeStage) (bp : b.prime=p) (prime : PrimeIndex.IsPrime p) (big : 503≤p)
    (depth : 60≤b.depth) (rate : b.δ=(a:Rat)/10000) (cap : a≤5000) (short : k≤60) (next : p<q)
    (enough : 13224/p≤cut) (smaller : oldCut≤cut) (tiny : oldCut<p) (count prior : Nat → Nat) (agree : ∀ m,m≤oldCut → count m=prior m)
    (bs : List PrimeStage) (g : Grid) (broad : Columns) (old new : Table) (univ : Broad.Valid g bs q broad)
    (V : Valid prior oldCut bs q old) (test : rangeOK (check p a k count g broad old new) 0 (new.size+1)=true) :
    Valid count cut (b::bs) p new := by
  subst p; intro h hh live ds R state
  have checked:=each test h (by omega)
  unfold check at checked; simp only [live,Bool.not_true,Bool.false_or] at checked
  obtain ⟨G,js⟩:=Bool.and_eq_true_iff.mp checked
  let child:=fun e => lookup g broad old (h*(e+1))
  have facts (e : Nat) : ProfileCell.Valid labels 1 bs (extend b.prime ds e) (child e) := by
    have L:=state.child smaller tiny R.positive e
    have oldKnown : Known prior oldCut (h*(e+1)) (extend b.prime ds e) := ⟨L.1,fun m hm => (L.2 m hm).trans (agree m hm)⟩
    exact lookup_valid univ V _ ((R.extend prime e).weaken (by omega)) oldKnown
  apply window (rank:=0) b (by omega) depth rate cap short ds R.positive count count
    (fun m hm => by rw [state.2 m (by omega)]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩)
    labels (fun _ _ => (by decide : 0<29)) (by decide) (by change 29≤b.prime; omega) bs child (fun e _ => facts e) (new.row h)
  · rw [state.1]; exact of_decide_eq_true G
  · intro i idx j layer
    obtain rfl : i=0 := by omega
    rw [state.1]; exact of_decide_eq_true (each js j layer)

end CoveringSystems.SavingLedger.MiddleCell
