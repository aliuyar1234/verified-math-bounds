import CoveringSystems.SavingDivisorLookup
import CoveringSystems.SavingSparseBook
import CoveringSystems.SavingTerminalHeights

noncomputable section
namespace CoveringSystems.SavingLedger.RoughStage.DivisorBits.Catalogue
open PackedLanes PackedLanes.Arithmetic WordCounts Census.Summary DivisorModel Core PrimeIndex ProfileCell ProfileCell.Sparse

def originCheck (ps : List Nat) (dom : Domain) (n mask : Nat) (key : Key) :=
  let raw:=code powers n smoothWidth
  decide (key.cut≤456 ∧ key.height=heightOf ps.reverse n ∧ key.height<32768 ∧
    key.counts=counts mask ∧ mask &&& visibility key.cut=raw &&& visibility key.cut) &&
    (decide (dom.limit≤key.cut) || dropOK (dom.limit+1) (key.cut+1) key.height
      (counts raw%radix^(dom.limit+1)) (dom.rates%radix^(dom.limit+1)))

theorem origin_checked {ps n ds dom mask} {key : Key} (hist : History ps n ds)
    (pr : ∀ p∈ps, IsPrime p) (ord : ps.Pairwise (·<·)) (reg : Regular 29 ds)
    (limit : dom.limit≤456) (rate : ∀ i, i≤dom.limit → get dom.rates i<16384)
    (ok : originCheck ps dom n mask key=true) : key.Known dom ds := by
  obtain ⟨header,suffix⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨cut,height,small,words,same⟩:=of_decide_eq_true header
  let raw:=code powers n smoothWidth
  have length:=hist.height pr ord
  have matchRaw (i : Nat) (hi : i≤456) := origin_word hist pr reg hi
  refine ⟨length.trans height.symm,?_,?_⟩
  · intro m hm
    have eq:=restrict (req:=needs) same (fun d hl hb=>encloses hl hb cut) m hm
    rw [words,lookup _ _ (by omega),eq]
    exact originAt hist pr reg (by omega)
  · intro m r ask past
    have seen:=ask.1;have covered:=ask.2
    rcases Bool.or_eq_true_iff.mp suffix with solved|paid
    · have low:=of_decide_eq_true solved;omega
    · rw [prefix_pack,prefix_pack] at paid
      have wordBounds (i : Nat) (hi : i<dom.limit+1) :
          get (counts raw) i+get dom.rates i<2^15 := by
        have A:=reg.count i
        have E:=matchRaw i (by omega)
        have R:=rate i (by omega)
        change get (counts raw) i+get dom.rates i<32768;change upTo ds i=get (counts raw) i at E;omega
      have cost:=dropped small wordBounds paid (by omega : key.cut+1≤m) (by omega : m<dom.limit+1)
      have E:=matchRaw m (by omega);change upTo ds m=get (counts raw) m at E;omega

def cashCheck (ps : List Nat) (t : Core.Table) (book : Book) (mask address : Nat→Nat) (i : Nat) :=
  let j:=address i
  decide (j<book.size ∧ t.value i≤1024*(book.price j).gain) &&
    originCheck ps book.domain (t.key i) (mask j) (book.key j)

theorem terminalRow {ps bs labels width} (table : Core.Table) (book : Book) (mask address : Nat→Nat)
    (pr : ∀ p∈ps,IsPrime p) (ord : ps.Pairwise (·<·)) (low : ∀ p∈ps,p<29)
    (limit : book.domain.limit≤456) (rates : ∀ i, i≤book.domain.limit → get book.domain.rates i<16384)
    (bank : book.Valid labels width 29 bs) (i : Nat) (ds : List Nat) (hist : History ps (table.key i) ds)
    (test : cashCheck ps table book mask address i=true) :
    (table.value i : Rat)≤(A:Rat)*saving 13225 bs ds := by
  obtain ⟨link,geometry⟩:=Bool.and_eq_true_iff.mp test
  obtain ⟨within,cash⟩:=of_decide_eq_true link
  have reg:=history_regular hist pr ord low
  have key:=origin_checked hist pr ord reg limit rates geometry
  have pay:=(bank (address i) within ds reg key).1
  have lower:=Rat.natCast_le_natCast.mpr cash
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at lower
  change _≤17592186044416*saving 13225 bs ds at pay
  change _≤18014398509481984*saving 13225 bs ds
  grind only

theorem terminal {ps bs labels width} (table : Core.Table) (book : Book) (mask address : Nat→Nat)
    (pr : ∀ p∈ps,IsPrime p) (ord : ps.Pairwise (·<·)) (low : ∀ p∈ps,p<29)
    (limit : book.domain.limit≤456) (rates : ∀ i, i≤book.domain.limit → get book.domain.rates i<16384)
    (bank : book.Valid labels width 29 bs) (checked : rangeOK (cashCheck ps table book mask address) 0 table.size=true) :
    Core.Valid ps bs table :=
  fun i hi ds hist=>terminalRow table book mask address pr ord low limit rates bank i ds hist (each checked i hi)

def mixedCheck (ps : List Nat) (g : FarBand.Grid) (row : FarBand.Columns) (table : Core.Table)
    (book : Book) (mask address : Nat→Nat) (i : Nat) :=
  decide (table.value i≤1024*g.gain row.gains (heightOf ps.reverse (table.key i))) ||
    cashCheck ps table book mask address i

/-- Only prices above the broad height bound need a projected state. -/
theorem mixedTerminal {ps bs labels width} (table : Core.Table) (g : FarBand.Grid) (row : FarBand.Columns)
    (book : Book) (mask address : Nat→Nat)
    (pr : ∀ p∈ps,IsPrime p) (ord : ps.Pairwise (·<·)) (low : ∀ p∈ps,p<29)
    (limit : book.domain.limit≤456) (rates : ∀ i, i≤book.domain.limit → get book.domain.rates i<16384)
    (broad : Broad.Valid g bs 29 row) (bank : book.Valid labels width 29 bs)
    (checked : rangeOK (mixedCheck ps g row table book mask address) 0 table.size=true) :
    Core.Valid ps bs table := by
  intro i hi ds hist
  rcases Bool.or_eq_true_iff.mp (each checked i hi) with cheap|fine
  · have gain:=Broad.gain_lookup broad.1 ds (history_regular hist pr ord low)
    rw [hist.height pr ord] at gain
    have cash:=Rat.natCast_le_natCast.mpr (of_decide_eq_true cheap)
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] at cash
    change _≤17592186044416*saving 13225 bs ds at gain
    change _≤18014398509481984*saving 13225 bs ds
    grind only
  · exact terminalRow table book mask address pr ord low limit rates bank i ds hist fine

end CoveringSystems.SavingLedger.RoughStage.DivisorBits.Catalogue
