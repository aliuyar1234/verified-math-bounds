import CoveringSystems.SavingIntegerRates

namespace CoveringSystems.SavingLedger.Broad
open RoughStage FarBand Census.Summary

structure Jump where
  target : Nat
  numerator : Nat
  denominator : Nat
  start : Nat
  count : Nat
  deriving DecidableEq

def Jump.actual (g : Grid) (i e : Nat) : Jump :=
  let h:=g.low i*(e+1)
  let u:=(g.low (i+1)-1)*(e+1)
  let l:=g.place h
  let r:=g.place u
  let jetOK:=decide (l≤g.size ∧ 0<g.low l ∧ g.low l≤h)
  let gainOK:=decide (l≤r ∧ l<g.size ∧ r<g.size ∧ g.low l≤h ∧ u<g.low (r+1) ∧ g.low 0≤h ∧ u<g.low g.size)
  ⟨l,if jetOK then h else 0,if jetOK then g.low l else 1,l,if gainOK then r-l+1 else 0⟩

def Jump.jet (v : Nat → Nat) (s : Jump) := v s.target*s.numerator/s.denominator

def Jump.gain (v : Nat → Nat) (s : Jump) := if s.count=0 then 0 else segmentMin v s.start (s.count-1)

theorem Jump.actual_jet (g : Grid) (i e : Nat) (v : Nat → Nat) :
    (actual g i e).jet v=g.jet v (g.low i*(e+1)) := by
  unfold actual jet Grid.jet; dsimp only
  split <;> simp_all <;> grind

theorem Jump.actual_gain (g : Grid) (i e : Nat) (v : Nat → Nat) :
    (actual g i e).gain v=g.rangeMin v (g.low i*(e+1)) ((g.low (i+1)-1)*(e+1)) := by
  unfold actual gain Grid.rangeMin; dsimp only
  split <;> simp_all <;> grind

def Jump.Holds (g : Grid) (cache : Nat → Nat → Jump) (width : Nat) := ∀ i,i≤g.size → ∀ e,e≤width → cache i e=actual g i e

def checkJumps (g : Grid) (cache : Nat → Nat → Jump) (width i : Nat) :=
  rangeOK (fun e => decide (cache i e=Jump.actual g i e)) 0 (width+1)

theorem Jump.of_test {g : Grid} {c : Nat → Nat → Jump} {w : Nat}
    (T : rangeOK (checkJumps g c w) 0 (g.size+1)=true) : Jump.Holds g c w := by
  intro i hi e he; exact of_decide_eq_true (each (each T i (by omega)) e (by omega))

private theorem positives_congr (p : Nat) (f g : Nat → Nat) (i k : Nat) (all : ∀ e,i<e → e≤i+k → f e=g e) :
    positives p f i k=positives p g i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [positives,positives,all (i+1) (by omega) (by omega),ih (i+1) (fun e a b => all e (by omega) (by omega))]

def fastCell (p a k h u i : Nat) (old new : Columns) (cache : Nat → Jump) (limit : Nat) :=
  let c:=broadRates p a h u
  let payoff:=fun e => if e=0 then old.gains i else (cache e).gain old.gains
  let gain:=step Core.D c (old.gains i) (positives p payoff 0 k) (replyWord p (fun j => old.jet j i))
  decide (0<h) && (decide (limit≤i) || (decide (missing p (least (13224/p)) (least (13224/p^2))≤u*p^2) && decide (new.gains i≤gain))) &&
    rangeOK (fun j => decide (new.jet j i≤inc p a h 29 id j+FixedLaw.lower p a k (fun e => (cache e).jet (old.jet j)))) 0 3

def fastTest (p a k : Nat) (g : Grid) (cache : Nat → Nat → Jump) (old new : Columns) (i : Nat) :=
  fastCell p a k (g.low i) (g.low (i+1)-1) i old new (cache i) g.size

theorem fast_test_sound {p a k w : Nat} {g : Grid} {cache : Nat → Nat → Jump} {old new : Columns}
    (prime : 1<p) (cap : a≤5000) (short : k≤w) (sound : Jump.Holds g cache w)
    (ck : rangeOK (fastTest p a k g cache old new) 0 (g.size+1)=true) :
    rangeOK (test p a k g old new) 0 (g.size+1)=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have idx : i≤g.size := by have := (List.mem_range'_1.mp hi).2; omega
  obtain ⟨left,js⟩:=Bool.and_eq_true_iff.mp (each ck i (by omega))
  obtain ⟨start,limit⟩:=Bool.and_eq_true_iff.mp left
  apply Bool.and_eq_true_iff.mpr; constructor
  · apply Bool.and_eq_true_iff.mpr; refine ⟨start,?_⟩
    apply Bool.or_eq_true_iff.mpr
    rcases Bool.or_eq_true_iff.mp limit with stop|pay
    · exact Or.inl stop
    · right; obtain ⟨cost,check⟩:=Bool.and_eq_true_iff.mp pay
      have F:=of_decide_eq_true check
      have costs:=broadRates_eq (l:=g.low i) prime cap (of_decide_eq_true cost)
      rw [costs] at F
      have pos:=positives_congr p (fun e => if e=0 then old.gains i else (cache i e).gain old.gains) (gainRow g old i) 0 k (by
        intro e lower upper; rw [ite_eq_right (by omega),sound i idx e (by omega),Jump.actual_gain,gainRow,ite_eq_right (by omega)])
      apply decide_eq_true; unfold gainCost; dsimp only; rw [←pos]; exact F
  · apply List.all_eq_true.mpr; intro j hj
    have bound:=of_decide_eq_true (each js j (by have := (List.mem_range'_1.mp hj).2; omega))
    have eq : FixedLaw.lower p a k (fun e => (cache i e).jet (old.jet j))=FixedLaw.lower p a k (fun e => g.jet (old.jet j) (g.low i*(e+1))) := by
      unfold FixedLaw.lower; congr 2; apply List.map_congr_left; intro e he
      dsimp only; rw [sound i idx e (by have := List.mem_range.mp he; omega),Jump.actual_jet]
    apply decide_eq_true; unfold jetCost; rw [←eq]; exact bound

end CoveringSystems.SavingLedger.Broad
