import CoveringSystems.SavingGenericOrigin

namespace CoveringSystems.SavingLedger.ProfileCell
open DivisorModel RoughStage Census.Summary

/-- Count a visible divisor at its first positive prime power. Higher powers exceed this window. -/
theorem counts_after (ds : List Nat) (pos : ∀ t∈ds,0<t) {p m} (large : 29≤p) (cut : m<29^2) (e : Nat) :
    upTo (extend p ds e) m=upTo ds m+(if e=0 then 0 else upTo ds (m/p)) := by
  induction e with
  | zero => simp [extend]
  | succ e ih =>
    rw [upTo_step ds _ _ _ (by omega),ih]
    cases e with
    | zero => simp
    | succ i =>
      have power:=Nat.le_trans (Nat.pow_le_pow_left large 2) (Nat.pow_le_pow_right (by omega : 0<p) (by omega : 2≤i+1+1))
      rw [Nat.div_eq_of_lt (by omega : m<p^(i+1+1)),no_small_at_zero pos]; simp

def Tracked (seen : Nat → Bool) (count : Nat → Nat) (h : Nat) (ds : List Nat) :=
  ds.length=h ∧ ∀ m,seen m=true → upTo ds m=count m

theorem Tracked.advance {seen count h ds} (state : Tracked seen count h ds) (pos : ∀ t∈ds,0<t) {p} (large : 29≤p)
    (after : Nat → Bool) (sub : ∀ m,after m=true → m<29^2 ∧ seen m=true ∧ seen (m/p)=true)
    (e : Nat) : Tracked after (fun m => count m+if e=0 then 0 else count (m/p)) (h*(e+1)) (extend p ds e) := by
  refine ⟨by rw [length_extend,state.1],?_⟩
  intro m hit; obtain ⟨cut,A,B⟩:=sub m hit; rw [counts_after ds pos large cut,state.2 m A,state.2 _ B]

def HasQueries (p : Nat) (labels : Nat → Nat) (width : Nat) (seen : Nat → Bool) :=
  seen (13224/p)=true ∧ seen (13224/p^2)=true ∧ ∀ i,i<width → ∀ e,e≤3 →
    seen (13224/p/(labels i)^e)=true ∧ seen (13224/p^2/(labels i)^e)=true

private theorem sum_eq (f g : Nat → Nat) (j : Nat) (same : ∀ e,e≤j → f e=g e) : colSum f j=colSum g j := by
  induction j with
  | zero => exact same 0 (Nat.le_refl _)
  | succ j ih => rw [colSum,colSum,same _ (Nat.le_refl _),ih (fun i h => same i (by omega))]

theorem query_step {a k width rank h : Nat} {seen : Nat → Bool} (b : PrimeStage) (big : 29≤b.prime) (depth : 60≤b.depth)
    (rate : b.δ=(a:Rat)/10000) (cap : a≤5000) (short : k≤60) (ds : List Nat) (pos : ∀ t∈ds,0<t)
    (count : Nat → Nat) (known : Tracked seen count h ds)
    (labels : Nat → Nat) (wide : ∀ i,i<width → 0<labels i) (rankFits : rank<width) (label : labels rank≤b.prime)
    (queries : HasQueries b.prime labels width seen) (bs : List PrimeStage) (child : Nat → Cell)
    (children : ∀ e,e≤k → Valid labels width bs (extend b.prime ds e) (child e)) (new : Cell)
    (gain : new.gain≤natGain b.prime a h k rank count count child)
    (jets : ∀ i,i<width → ∀ j,j<3 → new.jet i j≤jetCost b.prime a h k labels count child i j) :
    Valid labels width (b::bs) ds new := by
  apply one b big depth rate cap short ds pos (upTo ds) (upTo ds) (fun _ _ => ⟨Nat.le_refl _,Nat.le_refl _⟩)
    labels wide rankFits label bs child children new
  · have F:=Nat.le_trans gain (natGain_sound (by omega) cap ..)
    rw [known.1]; unfold gainCost bounded
    rw [known.2 _ queries.1,known.2 _ queries.2.1]; exact F
  · intro i idx j layer; rw [known.1]
    have same (e : Nat) (small : e≤3) :
        col b.prime h (labels i) (upTo ds) e=col b.prime h (labels i) count e := by
      obtain ⟨A,B⟩:=queries.2.2 i idx e small; unfold col; rw [known.2 _ A,known.2 _ B]
    have eq : inc b.prime a h (labels i) (upTo ds) j=inc b.prime a h (labels i) count j := by
      unfold inc; dsimp only; rw [same (j+1) (by omega),sum_eq _ _ j (fun e small => same e (by omega))]
    unfold jetCost; rw [eq]; exact jets i idx j layer

end CoveringSystems.SavingLedger.ProfileCell
