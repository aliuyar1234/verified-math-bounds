import CoveringSystems.SavingPackedProfile

namespace CoveringSystems.SavingLedger.MiddleCell
open DivisorModel RoughStage Census.Summary FarBand ProfileCell HeightAtoms

def natCheck (p a k : Nat) (count : Nat → Nat) (g : Grid) (broad : Columns) (old new : Table) (h : Nat) :=
  let child:=fun e => lookup g broad old (h*(e+1))
  !new.active h || (decide ((new.row h).gain≤natGain p a h k 0 count count child) &&
    rangeOK (fun j => decide ((new.row h).jet 0 j≤jetCost p a h k labels count child 0 j)) 0 3)

theorem natChecked {p a k count g broad old new} (prime : 1<p) (cap : a≤5000)
    (ok : rangeOK (natCheck p a k count g broad old new) 0 (new.size+1)=true) :
    rangeOK (check p a k count g broad old new) 0 (new.size+1)=true := by
  apply List.all_eq_true.mpr; intro h hh
  have t:=each ok h (by have := (List.mem_range'_1.mp hh).2; omega)
  rcases Bool.or_eq_true_iff.mp t with quiet|both
  · exact Bool.or_eq_true_iff.mpr (Or.inl quiet)
  · obtain ⟨pay,js⟩:=Bool.and_eq_true_iff.mp both
    exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.le_trans (of_decide_eq_true pay) (natGain_sound prime cap ..)),js⟩))

def empty : Table := ⟨0,fun _ => false,fun _ => zero⟩

theorem empty_valid (count : Nat → Nat) (cut : Nat) (bs : List PrimeStage) (next : Nat) : Valid count cut bs next empty := by
  intro h idx active; contradiction

theorem scheduled {p q a k oldCut cut start stop H : Nat} (order : start≤stop) (small : stop≤100003) (big : 503≤p)
    (later : p<q) (cap : a≤5000) (short : k≤60) (depth : 60≤H) (key : Middle.keys start stop=[(p,a)])
    (enough : 13224/p≤cut) (smaller : oldCut≤cut) (tiny : oldCut<p) (count prior : Nat → Nat) (agree : ∀ m,m≤oldCut → count m=prior m)
    (g : Grid) (broad : Columns) (old new : Table) (univ : Broad.Valid g (R4.between stop 300000000 H) q broad)
    (V : Valid prior oldCut (R4.between stop 300000000 H) q old) (test : rangeOK (check p a k count g broad old new) 0 (new.size+1)=true) :
    Valid count cut (R4.between start 300000000 H) p new := by
  obtain ⟨b,span,bp,pr,rate,deep⟩:=Broad.single small depth key
  rw [StrikeGrid.between_append order (by omega : stop≤300000000),span,List.singleton_append]
  exact one b bp pr big deep rate cap short later enough smaller tiny count prior agree _ g broad old new univ V test

end CoveringSystems.SavingLedger.MiddleCell
