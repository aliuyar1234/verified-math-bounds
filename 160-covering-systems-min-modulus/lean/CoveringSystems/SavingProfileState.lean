import CoveringSystems.SavingProfileHistory

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel Census.Summary

private theorem take_next_le (f : Nat → Nat) (t : Nat) (xs : List Nat) (all : ∀ x∈xs,f x≤t) (k : Nat) :
    ((xs.take (k+1)).map f).sum≤t+((xs.take k).map f).sum := by
  induction k generalizing xs with
  | zero => cases xs with
    | nil => simp
    | cons x xs => simpa using all x (by simp)
  | succ k ih => cases xs with
    | nil => simp
    | cons x xs =>
      have H:=ih xs (fun y hy => all y (by simp [hy]))
      simp only [List.take_succ_cons,List.map_cons,List.sum_cons]; omega

def firstCount (f : Nat → Nat) (m k : Nat) (xs : List Nat) := ((xs.take k).map (fun q => f (m/q))).sum

theorem greedy_upper (f : Nat → Nat) (mono : ∀ i j,i≤j → f i≤f j) (m : Nat) (xs : List Nat)
    (sorted : xs.Pairwise (·≤·)) (pos : ∀ q∈xs,0<q) (k : Nat) : upperHits f m xs k≤firstCount f m k xs := by
  induction xs generalizing k with
  | nil => simp [upperHits,firstCount]
  | cons q qs ih =>
    have order:=List.pairwise_cons.mp sorted
    have H:=ih order.2 (fun p hp => pos p (by simp [hp]))
    cases k with
    | zero => simp [upperHits,firstCount]
    | succ k =>
      rw [upperHits,Nat.max_le]; refine ⟨?_,?_⟩
      · apply Nat.le_trans (H (k+1))
        exact take_next_le (fun p => f (m/p)) _ qs (fun p hp => mono _ _ (Nat.div_le_div_left (order.1 p hp) (pos q (by simp)))) k
      · exact Nat.add_le_add_left (H k) _

/-- The mask is the list of earlier positive prime exponents still visible to a local column. -/
structure ProfileState (base : List Nat) (previous : List Nat) (cut w : Nat) (mask : Option (List Nat)) (ds : List Nat) : Prop where
  realize : ∃ hs,Path base w hs ds ∧ hs.Sublist previous ∧ ∀ m,mask=some m → visible cut hs=m

theorem ProfileState.initial (base : List Nat) (cut : Nat) : ProfileState base [] cut 1 (some []) base :=
  ⟨⟨[],.start,.slnil,fun _ eq => (Option.some.inj eq)⟩⟩

theorem ProfileState.forget {base previous cut w mask ds} (s : ProfileState base previous cut w mask ds) : ProfileState base previous cut w none ds := by
  obtain ⟨hs,P,sub,_⟩:=s.realize; exact ⟨⟨hs,P,sub,by simp⟩⟩

theorem ProfileState.height {base previous cut w mask ds} (s : ProfileState base previous cut w mask ds) : ds.length=base.length*w := by
  obtain ⟨_,p,_,_⟩:=s.realize; exact p.shape.1

theorem ProfileState.masked {base previous cut w mask ds} (s : ProfileState base previous cut w (some mask) ds)
    (pos : ∀ t∈base,0<t) (m : Nat) (small : m<29^2) (seen : m≤cut) : upTo ds m=maskCount (upTo base) mask m := by
  obtain ⟨hs,path,_,vis⟩:=s.realize; rw [path.mask_count pos small seen,vis mask rfl]

def nextMask (cut p e : Nat) (mask : List Nat) := visible cut mask++(if e=0 ∨ cut<p then [] else [p])

theorem ProfileState.child {base previous cut w mask ds} (s : ProfileState base previous cut w mask ds) {next p : Nat}
    (clip : next≤cut) (rough : 29≤p) (e : Nat) : ProfileState base (previous++[p]) next (w*(e+1)) (mask.map (nextMask next p e)) (extend p ds e) := by
  obtain ⟨hs,path,sub,vis⟩:=s.realize
  refine ⟨⟨_,path.advance p e rough,?_,?_⟩⟩
  · by_cases zero : e=0
    · rw [ite_eq_left zero]; exact sub.trans (List.sublist_append_left ..)
    · rw [ite_eq_right zero]; exact sub.append_right [p]
  · intro m eq; cases mask with
    | none => simp at eq
    | some keys =>
      change some (nextMask next p e keys)=some m at eq
      rw [←Option.some.inj eq,visible_advance clip,vis keys rfl]; rfl

theorem ProfileState.bounds {base previous cut w mask ds} (s : ProfileState base previous cut w mask ds)
    (pos : ∀ t∈base,0<t) (order : previous.Pairwise (·≤·)) (pr : ∀ q∈previous,0<q)
    {hi size : Nat} (top : ∀ q∈previous,q≤hi) (words : Nat → Nat) (tests : rangeOK (hitTest words size) 0 (size+1)=true)
    (inside : w≤size) (m : Nat) (small : m<29^2) : lowerCount (upTo base) hi w m≤upTo ds m ∧
    upTo ds m≤upTo base m+firstCount (upTo base) m (words w) previous := by
  obtain ⟨hs,path,sub,_⟩:=s.realize
  have B:=path.generic_counts pos sub top (path.hit_count size words tests inside) small
  exact ⟨B.1,Nat.le_trans B.2 (Nat.add_le_add_left (greedy_upper (upTo base) (fun _ _ => count_order) m previous order pr (words w)) _)⟩

end CoveringSystems.SavingLedger.RoughStage
