import CoveringSystems.SavingBitTerminal

noncomputable section
namespace CoveringSystems.SavingLedger.RoughStage.DivisorBits.Catalogue
open PackedLanes PackedLanes.Arithmetic WordCounts Census.Summary DivisorModel Core PrimeIndex ProfileCell ProfileCell.Sparse

def addedMask (p : Nat) := if p≤113 then flag p else 0

def successorMask (p e x : Nat) := if e=0 then x else x ||| addedMask p

private theorem next_counts {p cut x : Nat} (prime : IsPrime p) (rough : 29≤p)
    (bound : cut≤13224/p) (fresh : x &&& addedMask p=0) (e m : Nat) (inside : m≤cut) :
    count needs (successorMask p e x) m=firstLayer p e (count needs x) m := by
  by_cases z : e=0
  · simp [successorMask,firstLayer,z]
  · simp only [successorMask,firstLayer,z,ite_false]
    exact grow (cut:=cut) fresh (fun d pos hi=>validRule prime rough pos (Nat.le_trans hi bound)) m inside

def edgeCheck (p e : Nat) (after : Domain) (src dst : Key) (x y : Nat) :=
  let maxQuery:=min src.cut after.limit
  let next:=successorMask p e x
  decide (src.cut≤456 ∧ src.cut≤13224/p ∧ dst.cut≤src.cut ∧ x &&& addedMask p=0 ∧
    dst.height=src.height*(e+1) ∧ dst.height<32768 ∧
    y &&& visibility dst.cut=next &&& visibility dst.cut) &&
    (decide (maxQuery≤dst.cut) || dropOK (maxQuery+1) (dst.cut+1) dst.height
      (counts next%radix^(maxQuery+1)) (after.rates%radix^(maxQuery+1)))

theorem edge_checked {p e ds} {before after : Domain} {src dst : Key} {x y : Nat}
    (prime : IsPrime p) (rough : 29≤p) (reg : Regular p ds)
    (nested : ∀ m r, after.Ask m r → before.Ask m r)
    (rates : ∀ m, m≤after.limit → get after.rates m<16384)
    (srcWord : src.counts=counts x) (dstWord : dst.counts=counts y)
    (parent : src.Known before ds) (test : edgeCheck p e after src dst x y=true) :
    dst.Known after (extend p ds e) := by
  obtain ⟨header,suffix⟩:=Bool.and_eq_true_iff.mp test
  obtain ⟨cut,bound,shrink,fresh,height,small,same⟩:=of_decide_eq_true header
  let n:=min src.cut after.limit
  let nxt:=successorMask p e x
  have P (m : Nat) (hi : m≤src.cut) : firstLayer p e (get src.counts) m=count needs nxt m := by
    have low:=Nat.le_trans (Nat.div_le_self m p) hi
    rw [next_counts prime rough bound fresh e m hi,srcWord]
    simp only [firstLayer,lookup _ _ (by omega : m≤456),lookup _ _ (by omega : m/p≤456)]
  unfold Key.Known
  rw [height]
  apply parent.advance rough e reg.positive (by omega) shrink nested
  · intro m hi;rw [P m (Nat.le_trans hi shrink),dstWord,lookup _ _ (by omega)]
    exact restrict (req:=needs) same (fun d low hd=>encloses low hd (by omega)) m hi
  · intro m r ask past within
    have seen:=ask.1;have amt:=ask.2
    have here : m≤n := Nat.le_min.mpr ⟨within,seen⟩
    rw [P m within,←lookup _ _ (by omega : m≤456),←height]
    rcases Bool.or_eq_true_iff.mp suffix with enough|paid
    · have h:=of_decide_eq_true enough;change n≤dst.cut at h;omega
    · rw [prefix_pack,prefix_pack] at paid
      have fits (i : Nat) (hi : i<n+1) : get (counts nxt) i+get after.rates i<2^15 := by
        have l:=Nat.min_le_left src.cut after.limit
        have u:=Nat.min_le_right src.cut after.limit
        have iLow : i≤src.cut := by dsimp [n] at hi;omega
        have afterLow : i≤after.limit := by dsimp [n] at hi;omega
        rw [lookup _ _ (by omega),←P i iLow]
        have iDiv:=Nat.le_trans (Nat.div_le_self i p) iLow
        have a:=parent.known i iLow
        have b:=parent.known (i/p) iDiv
        have c:=reg.count i
        have d:=reg.count (i/p)
        have r:=rates i afterLow
        unfold firstLayer;split <;> omega
      have pay:=dropped small fits paid (by omega : dst.cut+1≤m) (by omega : m<n+1)
      omega

end CoveringSystems.SavingLedger.RoughStage.DivisorBits.Catalogue
