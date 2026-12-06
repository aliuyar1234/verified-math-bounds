import CoveringSystems.SavingProfileHistory

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel Census.Summary

/-- At small thresholds the divisor counts are exact. At the remaining
thresholds the number of divisors above the threshold is already sufficient
for the corresponding scheduled cap. -/
structure CutoffCounts (asks : Nat → Nat → Prop) (cut height : Nat)
    (counts : Nat → Nat) (ds : List Nat) : Prop where
  length : ds.length = height
  known : ∀ m, m ≤ cut → upTo ds m = counts m
  above : ∀ m rate, asks m rate → cut < m → rate + upTo ds m ≤ height

private theorem complement_mono {xs ys : List Nat} (sub : xs.Sublist ys) (m : Nat) :
    xs.length - upTo xs m ≤ ys.length - upTo ys m := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih =>
    simp only [upTo, List.length_cons, List.countP_cons] at ih ⊢
    split <;> omega
  | @cons_cons left right x _ ih =>
    have L := List.countP_le_length (l:=left) (p:=fun d => decide (d≤m))
    have R := List.countP_le_length (l:=right) (p:=fun d => decide (d≤m))
    simp only [upTo, List.length_cons, List.countP_cons] at ih ⊢
    split <;> omega

/-- A positive exponent contributes just its first extra divisor layer at
every threshold below 29 squared. -/
def firstLayer (p e : Nat) (f : Nat → Nat) (m : Nat) :=
  f m + if e=0 then 0 else f (m/p)

theorem firstLayer_eq {p : Nat} (rough : 29 ≤ p) (e m : Nat) (small : m < 29^2)
    (ds : List Nat) (pos : ∀ d ∈ ds, 0 < d) :
    upTo (extend p ds e) m = firstLayer p e (upTo ds) m := by
  have P : Path ds (1*(e+1)) (if e=0 then [] else []++[p]) (extend p ds e) :=
    Path.start.advance p e rough
  have C := P.count pos m small
  by_cases zero : e=0 <;> simpa [firstLayer, zero] using C

theorem CutoffCounts.advance {before after : Nat → Nat → Prop} {cut next height f g ds}
    (known : CutoffCounts before cut height f ds) {p : Nat} (rough : 29 ≤ p) (e : Nat)
    (pos : ∀ d ∈ ds, 0 < d) (small : cut < 29^2) (shrink : next ≤ cut)
    (stillAsked : ∀ m t, after m t → before m t)
    (kept : ∀ m, m ≤ next → g m = firstLayer p e f m)
    (discarded : ∀ m t, after m t → next < m → m ≤ cut →
      t + firstLayer p e f m ≤ height*(e+1)) :
    CutoffCounts after next (height*(e+1)) g (extend p ds e) := by
  have len := (length_extend p ds e).trans (congrArg (·*(e+1)) known.length)
  have exactCount (m : Nat) (inside : m ≤ cut) :
      upTo (extend p ds e) m = firstLayer p e f m := by
    rw [firstLayer_eq rough e m (by omega) ds pos]
    simp only [firstLayer, known.known m inside, known.known (m/p) (Nat.le_trans (Nat.div_le_self ..) inside)]
  refine ⟨len, fun m h => (exactCount m (Nat.le_trans h shrink)).trans (kept m h).symm, ?_⟩
  intro m t ask above
  by_cases inside : m ≤ cut
  · rw [exactCount m inside]
    exact discarded m t ask above inside
  · have old := known.above m t (stillAsked m t ask) (by omega)
    have grow := complement_mono (sublist_extend ds p e) m
    have size : upTo (extend p ds e) m ≤ (extend p ds e).length := List.countP_le_length
    rw [known.length, len] at grow
    rw [len] at size
    omega

theorem CutoffCounts.interval {asks cut height f ds} (state : CutoffCounts asks cut height f ds)
    (m t : Nat) (ask : asks m t) :
    (if m ≤ cut then f m else 0) ≤ upTo ds m ∧
      upTo ds m ≤ (if m ≤ cut then f m else height-t) := by
  by_cases inside : m ≤ cut
  · simp [inside, state.known m inside]
  · have := state.above m t ask (by omega)
    simp [inside]; omega

/-- Keep the greatest visible threshold whose required surplus is still
undecided. The mixed-divisor queries up to the supplied floor stay visible. -/
def chooseCountCut (floor old height : Nat) (counts : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => floor
  | (m,t)::rest =>
    let next := chooseCountCut floor old height counts rest
    if m ≤ old ∧ height < t+counts m then max m next else next

theorem chooseCountCut_le {floor old : Nat} (order : floor ≤ old) (height counts qs) :
    chooseCountCut floor old height counts qs ≤ old := by
  induction qs with
  | nil => exact order
  | cons pair qs ih =>
    obtain ⟨m,t⟩ := pair
    unfold chooseCountCut; dsimp only
    split
    · exact Nat.max_le.mpr ⟨(by assumption : m≤old ∧ height<t+counts m).1,ih⟩
    · exact ih

theorem chooseCountCut_discard {floor old height counts qs m t} (ask : (m,t) ∈ qs)
    (above : chooseCountCut floor old height counts qs < m) (seen : m ≤ old) :
    t+counts m ≤ height := by
  induction qs with
  | nil => simp at ask
  | cons pair qs ih =>
    obtain ⟨q,v⟩ := pair
    simp only [chooseCountCut] at above
    rcases List.mem_cons.mp ask with eq|tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      split at above <;> omega
    · apply ih tail
      split at above <;> omega

theorem CutoffCounts.select {before : Nat → Nat → Prop} {qs : List (Nat × Nat)} {cut floor h f g ds}
    (known : CutoffCounts before cut h f ds) {p : Nat} (rough : 29 ≤ p) (e : Nat)
    (pos : ∀ d ∈ ds, 0 < d) (small : cut < 29^2) (floorLe : floor ≤ cut)
    (stillAsked : ∀ m t, (m,t) ∈ qs → before m t)
    (kept : ∀ m, m ≤ chooseCountCut floor cut (h*(e+1)) (firstLayer p e f) qs → g m = firstLayer p e f m) :
    CutoffCounts (fun m t => (m,t) ∈ qs) (chooseCountCut floor cut (h*(e+1)) (firstLayer p e f) qs)
      (h*(e+1)) g (extend p ds e) :=
  known.advance rough e pos small (chooseCountCut_le floorLe ..) stillAsked kept
    (fun _ _ ask above inside => chooseCountCut_discard ask above inside)

def lowCount (cut : Nat) (f : Nat → Nat) (m : Nat) := if m ≤ cut then f m else 0

def highCount (cut height threshold rate : Nat) (f : Nat → Nat) (m : Nat) :=
  if m ≤ cut then f m else if m = threshold then min m (height-rate) else m

theorem CutoffCounts.encloses {asks cut h f ds p} (state : CutoffCounts asks cut h f ds)
    (reg : Regular p ds) {threshold rate} (ask : asks threshold rate) (m : Nat) :
    lowCount cut f m ≤ upTo ds m ∧ upTo ds m ≤ highCount cut h threshold rate f m := by
  by_cases seen : m ≤ cut
  · simp [lowCount, highCount, seen, state.known m seen]
  · have bound := reg.count m
    by_cases same : m = threshold
    · subst m
      have pay := state.above threshold rate ask (by omega)
      simp [lowCount, highCount, seen]; omega
    · simp [lowCount, highCount, seen, same, bound]

end CoveringSystems.SavingLedger.RoughStage
