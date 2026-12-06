import CoveringSystems.SavingBroadState
import CoveringSystems.SavingRound

namespace CoveringSystems.SavingLedger.Broad
open DivisorModel PrimeStage RoughStage FarBand Census.Summary PrimeIndex

def least (m : Nat) := if m=0 then 0 else 1

private theorem least_le {p ds} (R : Regular p ds) (m : Nat) : least m≤upTo ds m := by
  unfold least; split
  · exact Nat.zero_le _
  · rename_i non; unfold upTo
    apply List.one_le_countP_iff.mpr; exact ⟨1,R.unit,decide_eq_true (by omega)⟩

def lowLoad (p h : Nat) := (word p h (13224/p) (13224/p^2):Rat)/(W:Rat)
def highLoad (p h : Nat) := ideal p h (least (13224/p)) (least (13224/p^2))

private theorem interval_load (b : PrimeStage) (big : 29≤b.prime) (depth : 60≤b.depth) (ds : List Nat) (R : Regular b.prime ds)
    {l u : Nat} (positive : 0<l) (lo : l≤ds.length) (hi : ds.length≤u) :
    lowLoad b.prime l≤linearValue (fun i => localLoad 13225 i b) ds ∧
    linearValue (fun i => localLoad 13225 i b) ds≤highLoad b.prime u := by
  let p:=b.prime; let f:=13224/p;let s:=13224/p^2
  obtain ⟨L,U⟩ := bounds b big depth ds R.positive (least_le R f) (least_le R s) (R.count f) (R.count s)
  have nn : 0≤linearValue (fun i => localLoad 13225 i b) ds := weight_nonneg _ _ (fun d => load_nonneg ..)
  have norm:=column_scale b lo id 1 0
  simp only [columnQuote,Nat.pow_zero,Nat.div_one,id_eq] at norm
  have B : max 0 (lower p ds.length f s)≤linearValue (fun i => localLoad 13225 i b) ds := by grind
  have lhs (x : Rat) (xp : 0≤x) : x*(l:Rat)≤x*(ds.length:Rat) := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr lo) xp
  have m:=Rat.le_of_mul_le_mul_right (Rat.le_trans (lhs _ (show 0≤max 0 (lower p l f s) by grind)) norm) (Rat.natCast_pos.mpr positive)
  have W1:=word_bound (h:=l) (f:=f) (s:=s) big
  constructor
  · apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<(W:Rat))
    rw [lowLoad,Rat.div_mul_cancel (by decide : (W:Rat)≠0),Rat.mul_comm (linearValue ..)]
    exact Rat.le_trans W1 (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans m B) Rat.natCast_nonneg)
  · have H:=Nat.mul_le_mul_right (p^2) hi
    have d : 0<(Rough.den p:Rat) := Rat.natCast_pos.mpr (Nat.mul_pos (by dsimp only [p]; omega) (Nat.pow_pos (by dsimp only [p]; omega)))
    have T:=Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr H) (Rat.le_of_lt (Rat.inv_pos.mpr d))
    apply Rat.le_trans U
    change ideal p ds.length (least f) (least s)≤ideal p u (least f) (least s)
    unfold ideal; simp only [Rat.div_def]; grind only

def jetCost (p a k : Nat) (g : Grid) (old : Columns) (i j : Nat) :=
  inc p a (g.low i) 29 id j+FixedLaw.lower p a k (fun e => g.jet (old.jet j) (g.low i*(e+1)))

def gainRow (g : Grid) (old : Columns) (i e : Nat) :=
  if e=0 then old.gains i else g.rangeMin old.gains (g.low i*(e+1)) ((g.low (i+1)-1)*(e+1))

def gainCost (p a k : Nat) (g : Grid) (old : Columns) (i : Nat) :=
  let c:=rounded p ((a:Rat)/10000) (lowLoad p (g.low i)) (highLoad p (g.low (i+1)-1))
  let row:=gainRow g old i
  step Core.D c (row 0) (positives p row 0 k) (replyWord p (fun j => old.jet j i))

def test (p a k : Nat) (g : Grid) (old new : Columns) (i : Nat) :=
  decide (0<g.low i) && (decide (g.size≤i) || decide (new.gains i≤gainCost p a k g old i)) &&
    rangeOK (fun j => decide (new.jet j i≤jetCost p a k g old i j)) 0 3

theorem one {p q a k : Nat} (b : PrimeStage) (prime : IsPrime p) (big : 29≤p) (pkey : b.prime=p)
    (rate : b.δ=(a:Rat)/10000) (cap : a≤5000) (depth : 60≤b.depth) (short : k≤60) (later : p<q)
    (bs : List PrimeStage) {g : Grid} (sort : g.sorted) (found : g.located) {old new : Columns}
    (valid : Valid g bs q old) (checks : rangeOK (test p a k g old new) 0 (g.size+1)=true) :
    Valid g (b::bs) p new := by
  subst p
  have extendR (ds : List Nat) (R : Regular b.prime ds) (e : Nat) := (R.extend prime e).weaken (q:=q) later
  have stays (ds : List Nat) (R : Regular b.prime ds) := R.weaken (Nat.le_of_lt later)
  constructor
  · intro i ds interval R
    obtain ⟨idx,lo,hi⟩:=interval
    obtain ⟨side,_⟩:=Bool.and_eq_true_iff.mp (each checks i (by omega))
    obtain ⟨lp,limit⟩:=Bool.and_eq_true_iff.mp side
    have positive:=of_decide_eq_true lp
    have check:=of_decide_eq_true ((Bool.or_eq_true_iff.mp limit).resolve_left (by simp [Nat.not_le.mpr idx]))
    obtain ⟨L,U⟩:=interval_load b big depth ds R positive lo (show ds.length≤g.low (i+1)-1 by omega)
    let c:=rounded b.prime b.δ (lowLoad b.prime (g.low i)) (highLoad b.prime (g.low (i+1)-1))
    have prices (j : Nat) (hj : j<3) := jet_at (valid.2 j hj) b.prime big ds (stays ds R) (Nat.le_of_lt idx) positive lo
    apply gain_at b bs ds (k:=k) (by omega) (by omega) c L U (rounded_valid b ..) (gainRow g old i) _ _ prices
    · simpa only [gainCost,←rate] using check
    · intro e _
      by_cases ze : e=0
      · subst e; exact valid.1 i ds ⟨idx,lo,hi⟩ (stays ds R)
      · have child:=gain_lookup valid.1 (extend b.prime ds e) (extendR ds R e)
        rw [length_extend] at child
        have le:=g.range_le sort found old.gains (Nat.mul_le_mul_right (e+1) lo)
          (Nat.mul_le_mul_right (e+1) (show ds.length≤g.low (i+1)-1 by omega))
        rw [gainRow,ite_eq_right ze]; exact Rat.le_trans (Rat.natCast_le_natCast.mpr le) child
  · intro j hj i idx r rp ds R lo
    have lists:=(Bool.and_eq_true_iff.mp (each checks i (by omega))).2
    have payment:=of_decide_eq_true (each lists j hj)
    have H:=normalized_local b big depth cap rate ds R.positive id (fun m _ => R.count m) 29 j (g.low i) (by decide) lo
    have mono:=Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left (virtual_local 13225 b rp j ds) (Rat.natCast_nonneg (a:=W))) (Rat.natCast_nonneg (a:=g.low i))
    have size : 0<ds.length := by have := R.unit; cases ds <;> simp_all
    apply normalized_jet b bs ds cap rate (by omega : k≤b.depth+1) (Rat.le_trans H mono) _ _ size payment
    intro e _
    exact jet_lookup (valid.2 j hj) rp (extend b.prime ds e) (extendR ds R e) lo (length_extend ..)

end CoveringSystems.SavingLedger.Broad
