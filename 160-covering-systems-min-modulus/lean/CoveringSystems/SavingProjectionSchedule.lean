import CoveringSystems.SavingProjectionTable

namespace CoveringSystems.SavingLedger.Projection
open DivisorModel RoughStage Census.Summary FarBand ProfileCell HeightAtoms

def linkRow (k n : Nat) (live : Nat → Bool) (old new : Table) (i : Nat) :=
  decide (new.which i<n) && rangeOK (fun e => linkTest old new i e &&
    (new.next i e==0 || e==0 || live (new.which i))) 0 (k+1)

def shapeRow (p : Nat) (before after : Layout) (old new : Table) (live : Nat → Bool) (i : Nat) :=
  let s:=new.shapes i
  shapeTest p before after s (old.shapes (s.next false)) false &&
    (!live i || shapeTest p before after s (old.shapes (s.next true)) true)

theorem scheduled {p q a k width rank n start stop H : Nat} (order : start≤stop) (small : stop≤100003)
    (big : 29≤p) (later : p<q) (cap : a≤5000) (short : k≤60) (depth : 60≤H)
    (catalog : Middle.keys start stop=[(p,a)]) (labels : Nat → Nat) (wide : ∀ i,i<width → 29≤labels i)
    (rankFits : rank<width) (label : labels rank≤p) (l after : Layout) (queries : HasQueries p labels width l.seen)
    (g : Grid) (broad now : Columns) (univ : Broad.Valid g (R4.between stop 300000000 H) q broad)
    (here : Broad.Valid g (R4.between start 300000000 H) p now) (old new : Table)
    (future : Valid labels width (R4.between stop 300000000 H) q after old) (live : Nat → Bool)
    (geom : rangeOK (shapeRow p l after old new live) 0 n=true)
    (links : rangeOK (linkRow k n live old new) 0 new.count=true)
    (prices : rangeOK (cellTest p a k width rank labels g broad now old new) 0 new.count=true) :
    Valid labels width (R4.between start 300000000 H) p l new := by
  obtain ⟨b,eq,bp,pr,rate,deep⟩:=Broad.single small depth catalog
  rw [StrikeGrid.between_append order (by omega : stop≤300000000),eq,List.singleton_append] at here ⊢
  apply one b bp pr big deep rate cap short later labels wide rankFits label l after queries _ g broad now univ here old new future
  · intro i idx e within used
    obtain ⟨inShape,edges⟩:=Bool.and_eq_true_iff.mp (each links i idx)
    have G:=Bool.and_eq_true_iff.mp (each geom (new.which i) (of_decide_eq_true inShape))
    by_cases zero : e=0
    · simpa [zero] using G.1
    · have E:=(Bool.and_eq_true_iff.mp (each edges e (by omega))).2
      have on : live (new.which i)=true := by simpa [zero,used] using E
      have target:=(Bool.or_eq_true_iff.mp G.2).resolve_left (by simp [on])
      simpa [zero] using target
  · intro i idx e within; exact (Bool.and_eq_true_iff.mp (each (Bool.and_eq_true_iff.mp (each links i idx)).2 e (by omega))).1
  · exact prices

def queryCheck (p width : Nat) (labels : Nat → Nat) (l : Layout) :=
  l.seen (13224/p) && l.seen (13224/p^2) && rangeOK (fun i => rangeOK (fun e =>
    l.seen (13224/p/(labels i)^e) && l.seen (13224/p^2/(labels i)^e)) 0 4) 0 width

theorem querySound {p width labels l} (t : queryCheck p width labels l=true) : HasQueries p labels width l.seen := by
  obtain ⟨first,all⟩:=Bool.and_eq_true_iff.mp t; obtain ⟨A,B⟩:=Bool.and_eq_true_iff.mp first
  exact ⟨A,B,fun i hi e he => Bool.and_eq_true_iff.mp (each (each all i hi) e (by omega))⟩

end CoveringSystems.SavingLedger.Projection
