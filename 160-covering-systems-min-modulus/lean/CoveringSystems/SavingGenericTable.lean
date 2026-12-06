import CoveringSystems.SavingPackedProfile

namespace CoveringSystems.SavingLedger.NearCell
open DivisorModel RoughStage Census.Summary FarBand ProfileCell

structure Table where
  enabled : Nat → Bool
  cell : Nat → Cell

def Table.Valid (labels : Nat → Nat) (width : Nat) (bs : List PrimeStage) (next cut : Nat) (past : Past) (b : Basis) (t : Table) :=
  ∀ w,w≤past.size → t.enabled w=true → NearCell.Valid labels width bs next cut past b w none (t.cell w)

def childCell (t : Table) (g : Grid) (broad : Columns) (basis : Basis) (size w : Nat) :=
  if w≤size ∧ t.enabled w=true then t.cell w else broadCell g broad (basis.height*w)

private theorem child_valid {labels width bs next cut past basis old grid broad} (univ : Broad.Valid grid bs next broad)
    (wide : ∀ i,i<width → 29≤labels i) (V : Table.Valid labels width bs next cut past basis old) (w : Nat) :
    Valid labels width bs next cut past basis w none (childCell old grid broad basis past.size w) := by
  unfold childCell; split
  · rename_i keep; exact V w keep.1 keep.2
  · exact fromBroad univ wide

def test (p a k rank width : Nat) (labels : Nat → Nat) (s following : Past) (basis : Basis)
    (g : Grid) (broad : Columns) (old new : Table) (w : Nat) :=
  let child:=fun e => childCell old g broad basis following.size (w*(e+1))
  let lo:=lower s basis w none;let hi:=upper s basis w none
  !new.enabled w || (decide ((new.cell w).gain≤natGain p a (basis.height*w) k rank lo hi child) &&
    rangeOK (fun i => rangeOK (fun j => decide ((new.cell w).jet i j≤jetCost p a (basis.height*w) k labels hi child i j)) 0 3) 0 width)

theorem table_step {p q a k width rank cut nextCut : Nat} (stage : PrimeStage) (bp : stage.prime=p) (prime : PrimeIndex.IsPrime p) (big : 29≤p)
    (depth : 60≤stage.depth) (rate : stage.δ=(a:Rat)/10000) (cap : a≤5000) (short : k≤60) (later : p<q)
    (enough : 13224/p≤cut) (smaller : nextCut≤cut) (labels : Nat → Nat) (wide : ∀ i,i<width → 29≤labels i)
    (rankFits : rank<width) (below : labels rank≤p) (s following : Past) (good : s.Good) (past : following.keys=s.keys++[p])
    (basis : Basis) (bs : List PrimeStage) (g : Grid) (broad : Columns) (univ : Broad.Valid g bs q broad)
    (old new : Table) (V : Table.Valid labels width bs q nextCut following basis old)
    (ck : rangeOK (test p a k rank width labels s following basis g broad old new) 0 (s.size+1)=true) :
    Table.Valid labels width (stage::bs) p cut s basis new := by
  intro w within enabled; have T:=each ck w (by omega)
  unfold test at T; simp only [enabled,Bool.not_true,Bool.false_or] at T
  obtain ⟨G,js⟩:=Bool.and_eq_true_iff.mp T
  let cell:=fun e => childCell old g broad basis following.size (w*(e+1))
  apply one stage bp prime big depth rate cap short later enough smaller labels
    (fun i ix => by have := wide i ix; omega) rankFits below s following good past basis w within none bs cell
    (fun e _ => child_valid univ wide V _) (new.cell w)
  · exact Nat.le_trans (of_decide_eq_true G) (natGain_sound (by omega) cap ..)
  · intro i idx j layer; exact of_decide_eq_true (each (each js i idx) j layer)

theorem scheduled {p q a k width rank cut nextCut start stop H : Nat} (span : start≤stop) (small : stop≤100003)
    (big : 29≤p) (later : p<q) (cap : a≤5000) (short : k≤60) (depth : 60≤H) (key : HeightAtoms.Middle.keys start stop=[(p,a)])
    (enough : 13224/p≤cut) (smaller : nextCut≤cut) (labels : Nat → Nat) (wide : ∀ i,i<width → 29≤labels i)
    (rankFits : rank<width) (below : labels rank≤p) (s following : Past) (good : s.Good) (past : following.keys=s.keys++[p])
    (basis : Basis) (g : Grid) (broad : Columns) (univ : Broad.Valid g (R4.between stop 300000000 H) q broad)
    (old new : Table) (V : Table.Valid labels width (R4.between stop 300000000 H) q nextCut following basis old)
    (ck : rangeOK (test p a k rank width labels s following basis g broad old new) 0 (s.size+1)=true) :
    Table.Valid labels width (R4.between start 300000000 H) p cut s basis new := by
  obtain ⟨b,eq,bp,pr,rate,deep⟩:=Broad.single small depth key
  rw [StrikeGrid.between_append span (by omega : stop≤300000000),eq,List.singleton_append]
  exact table_step b bp pr big deep rate cap short later enough smaller labels wide rankFits below s following good past basis _ g broad univ old new V ck

end CoveringSystems.SavingLedger.NearCell
