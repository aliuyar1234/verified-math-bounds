import CoveringSystems.SavingProfileCell

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel Census.Summary

theorem no_small_at_zero {ds : List Nat} (pos : ∀ t∈ds,0<t) : upTo ds 0=0 := by
  apply List.countP_eq_zero.mpr; intro t ht bad; have := of_decide_eq_true bad; have := pos t ht; omega

def visible (cut : Nat) (hits : List Nat) := hits.filter (fun q => decide (q≤cut))

theorem visible_drop {small large : Nat} (le : small≤large) (hits : List Nat) : visible small (visible large hits)=visible small hits := by
  induction hits with
  | nil => rfl
  | cons q qs ih =>
    by_cases keep : q≤small
    · simp [visible,keep,Nat.le_trans keep le] at ih ⊢; exact ih
    · by_cases old : q≤large <;> simp [visible,keep,old] at ih ⊢ <;> exact ih

theorem visible_advance {small large : Nat} (le : small≤large) (hits : List Nat) (p e : Nat) :
    visible small (if e=0 then hits else hits++[p])=
    visible small (visible large hits)++(if e=0 ∨ small<p then [] else [p]) := by
  rw [visible_drop le]; by_cases zero : e=0
  · simp [zero]
  · by_cases above : small<p
    · simp [zero,above,visible,List.filter_append,Nat.not_le.mpr above]
    · simp [zero,above,visible,List.filter_append,show p≤small by omega]

private theorem keep_counts (base : List Nat) (pos : ∀ d∈base,0<d) (m cut : Nat) (small : m≤cut) (hits : List Nat) :
    (hits.map (fun q => upTo base (m/q))).sum=((visible cut hits).map (fun q => upTo base (m/q))).sum := by
  induction hits with
  | nil => rfl
  | cons q qs ih =>
    by_cases keep : q≤cut
    · simpa only [visible,List.filter_cons,decide_eq_true keep,ite_true,List.map_cons,List.sum_cons,Nat.add_right_inj] using ih
    · simp only [visible,List.filter_cons,decide_eq_false keep,List.map_cons,List.sum_cons,Nat.div_eq_of_lt (by omega : m<q),no_small_at_zero pos,Nat.zero_add]; exact ih

def maskCount (f : Nat → Nat) (visibleHits : List Nat) (m : Nat) := f m+(visibleHits.map (fun q => f (m/q))).sum

theorem Path.mask_count {base w hits ds} (path : Path base w hits ds) (pos : ∀ d∈base,0<d)
    {m cut : Nat} (small : m<29^2) (seen : m≤cut) : upTo ds m=maskCount (upTo base) (visible cut hits) m := by
  rw [path.count pos m small,keep_counts base pos m cut seen hits]; rfl

theorem Path.empty_state {base w hits ds} (path : Path base w hits ds) (empty : hits=[]) : w=1 := by
  induction path with
  | start => rfl
  | @advance w hs ds hist q e big ih =>
    by_cases zero : e=0
    · simp only [zero,ite_true] at empty; simp [zero,ih empty]
    · simp [zero] at empty

def hitTest (cap : Nat → Nat) (n i : Nat) := decide (i=0) || rangeOK (fun e => decide (n<i*(e+2) ∨ cap i+1≤cap (i*(e+2)))) 0 n

theorem Path.hit_count {base w hits ds} (path : Path base w hits ds) (n : Nat) (cap : Nat → Nat)
    (test : rangeOK (hitTest cap n) 0 (n+1)=true) (le : w≤n) : hits.length≤cap w := by
  induction path with
  | start => exact Nat.zero_le _
  | @advance w hs ds hist q e _ ih =>
    have wp : 0<w := by have := hist.shape.2; have := Nat.two_pow_pos hs.length; omega
    have old : w≤n := by have := Nat.mul_le_mul_left w (show 1≤e+1 by omega); omega
    have H:=ih old
    cases e with
    | zero => simpa only [ite_true,Nat.zero_add,Nat.mul_one] using H
    | succ x =>
      change w*(x+2)≤n at le
      have bounded : x<n := by have := Nat.mul_le_mul_right (x+2) (show 1≤w by omega); omega
      have row:=(Bool.or_eq_true_iff.mp (each test w (by omega))).resolve_left (by simp [Nat.ne_of_gt wp])
      have check:=of_decide_eq_true (each row x bounded)
      simp only [Nat.succ_ne_zero,ite_false,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
      change hs.length+1≤cap (w*(x+2)); omega

/-- The largest possible sum over any retained subsequence of at most k hits. -/
def upperHits (f : Nat → Nat) (m : Nat) : List Nat → Nat → Nat
  | [],_ => 0
  | _::_,0 => 0
  | q::qs,k+1 => max (upperHits f m qs (k+1)) (f (m/q)+upperHits f m qs k)

private theorem upper_sublist (f : Nat → Nat) (m : Nat) {xs ys : List Nat} (sub : xs.Sublist ys) (k : Nat) (le : xs.length≤k) :
    (xs.map (fun q => f (m/q))).sum≤upperHits f m ys k := by
  induction sub generalizing k with
  | slnil => simp
  | cons q sub ih =>
    cases k with
    | zero => have empty:=List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le); simp [empty]
    | succ k => exact Nat.le_trans (ih _ le) (Nat.le_max_left ..)
  | cons_cons q sub ih =>
    cases k with
    | zero => simp at le
    | succ k =>
      simp only [List.map_cons,List.sum_cons]; apply Nat.le_trans _ (Nat.le_max_right ..)
      exact Nat.add_le_add_left (ih k (by simpa using le)) _

private theorem one_summand (f : Nat → Nat) {x : Nat} {xs : List Nat} (mem : x∈xs) : f x≤(xs.map f).sum := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl|sub
    · simp
    · exact Nat.le_trans (ih sub) (by simp)

def lowerCount (f : Nat → Nat) (previous w m : Nat) := f m+(if w≤1 then 0 else f (m/previous))

theorem Path.generic_counts {base w hits ds} (path : Path base w hits ds) (pos : ∀ d∈base,0<d)
    {candidates : List Nat} (sub : hits.Sublist candidates) {hi bound : Nat} (upper : ∀ q∈candidates,q≤hi)
    (size : hits.length≤bound) {m : Nat} (small : m<29^2) :
    lowerCount (upTo base) hi w m≤upTo ds m ∧ upTo ds m≤upTo base m+upperHits (upTo base) m candidates bound := by
  rw [path.count pos m small]; constructor
  · unfold lowerCount; apply Nat.add_le_add_left; split
    · exact Nat.zero_le _
    · rename_i h; cases hits with
      | nil => have := path.empty_state rfl; omega
      | cons q qs =>
        have hit : q∈q::qs := by simp
        have big:=path.hit_primes q hit
        exact Nat.le_trans (count_order (Nat.div_le_div_left (upper q (sub.subset hit)) (by omega))) (one_summand (fun t => upTo base (m/t)) hit)
  · exact Nat.add_le_add_left (upper_sublist (upTo base) m sub bound size) _

end CoveringSystems.SavingLedger.RoughStage
