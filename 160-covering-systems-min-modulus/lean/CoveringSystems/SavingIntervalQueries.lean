import CoveringSystems.SavingExactQueries

namespace CoveringSystems.SavingLedger.ProfileCell
open DivisorModel RoughStage Census.Summary

def TrackedRange (seen : Nat → Bool) (low high : Nat → Nat) (h : Nat) (ds : List Nat) :=
  ds.length=h ∧ ∀ m,seen m=true → low m≤upTo ds m ∧ upTo ds m≤high m

/-- All primes in an interval may share the same two conservative count vectors. -/
theorem TrackedRange.advance {seen low high h ds} (state : TrackedRange seen low high h ds)
    (pos : ∀ t∈ds,0<t) {p fromP toP} (rough : 29≤p) (positive : 0<fromP) (left : fromP≤p) (right : p≤toP)
    (after : Nat → Bool) (sub : ∀ m,after m=true → m<29^2 ∧ seen m=true ∧ seen (m/fromP)=true ∧ seen (m/toP)=true)
    (e : Nat) : TrackedRange after (fun m => low m+if e=0 then 0 else low (m/toP))
      (fun m => high m+if e=0 then 0 else high (m/fromP)) (h*(e+1)) (extend p ds e) := by
  refine ⟨by rw [length_extend,state.1],?_⟩
  intro m hit; obtain ⟨small,now,U,L⟩:=sub m hit
  rw [counts_after ds pos rough small]
  have A:=state.2 m now; by_cases zero : e=0
  · simpa only [zero,ite_true,Nat.add_zero] using A
  · simp only [ite_eq_right zero]; have B:=state.2 (m/toP) L; have C:=state.2 (m/fromP) U
    have X:=count_order (ds:=ds) (Nat.div_le_div_left right (by omega : 0<p) (a:=m))
    have Y:=count_order (ds:=ds) (Nat.div_le_div_left left positive (a:=m))
    exact ⟨Nat.add_le_add A.1 (Nat.le_trans B.1 X),Nat.add_le_add A.2 (Nat.le_trans Y C.2)⟩

theorem TrackedRange.relax {seen l u h ds} (state : TrackedRange seen l u h ds) {ll uu : Nat → Nat}
    (bounds : ∀ m,seen m=true → ll m≤l m ∧ u m≤uu m) : TrackedRange seen ll uu h ds := by
  refine ⟨state.1,fun m hit => ⟨Nat.le_trans (bounds m hit).1 (state.2 m hit).1,Nat.le_trans (state.2 m hit).2 (bounds m hit).2⟩⟩

private theorem sum_match (f g : Nat → Nat) (j : Nat) (same : ∀ e,e≤j → f e=g e) : colSum f j=colSum g j := by
  induction j with
  | zero => exact same 0 (Nat.le_refl _)
  | succ j ih => rw [colSum,colSum,same _ (Nat.le_refl _),ih (fun i h => same i (by omega))]

theorem interval_step {a k width rank h : Nat} {seen : Nat → Bool} (b : PrimeStage) (big : 29≤b.prime) (depth : 60≤b.depth)
    (rate : b.δ=(a:Rat)/10000) (cap : a≤5000) (short : k≤60) (ds : List Nat) (pos : ∀ t∈ds,0<t)
    (lo hi : Nat → Nat) (known : TrackedRange seen lo hi h ds)
    (labels : Nat → Nat) (wide : ∀ i,i<width → 0<labels i) (rankFits : rank<width) (label : labels rank≤b.prime)
    (queries : HasQueries b.prime labels width seen) (bs : List PrimeStage) (child : Nat → Cell)
    (children : ∀ e,e≤k → Valid labels width bs (extend b.prime ds e) (child e)) (new : Cell)
    (gain : new.gain≤natGain b.prime a h k rank lo hi child)
    (jets : ∀ i,i<width → ∀ j,j<3 → new.jet i j≤jetCost b.prime a h k labels hi child i j) :
    Valid labels width (b::bs) ds new := by
  let pad (f : Nat → Nat) (m : Nat) := if seen m=true then f m else upTo ds m
  have E (f : Nat → Nat) (m : Nat) (q : seen m=true) : pad f m=f m := ite_eq_left q
  apply one b big depth rate cap short ds pos (pad lo) (pad hi) (fun m _ => by
    by_cases q : seen m=true
    · rw [E lo m q,E hi m q]; exact known.2 m q
    · simp [pad,q]) labels wide rankFits label bs child children new
  · have F:=Nat.le_trans gain (natGain_sound (by omega) cap ..)
    rw [known.1]; unfold gainCost bounded
    rw [E hi _ queries.1,E hi _ queries.2.1,E lo _ queries.1,E lo _ queries.2.1]; exact F
  · intro i idx j layer; rw [known.1]
    have same (e : Nat) (small : e≤3) :
        col b.prime h (labels i) (pad hi) e=col b.prime h (labels i) hi e := by
      obtain ⟨A,B⟩:=queries.2.2 i idx e small; unfold col; rw [E hi _ A,E hi _ B]
    have eq : inc b.prime a h (labels i) (pad hi) j=inc b.prime a h (labels i) hi j := by
      unfold inc; dsimp only; rw [same (j+1) (by omega),sum_match _ _ j (fun e small => same e (by omega))]
    unfold jetCost; rw [eq]; exact jets i idx j layer

end CoveringSystems.SavingLedger.ProfileCell
