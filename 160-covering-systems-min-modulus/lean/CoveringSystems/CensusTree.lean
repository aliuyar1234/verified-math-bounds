import CoveringSystems.FoldedLedger
import CoveringSystems.ScalarAfter31

namespace CoveringSystems.Census
open Rough DivisorModel FixedLaw

private theorem count_order {xs ys : List Nat} (h : xs.Sublist ys) (m : Nat) : count xs m≤count ys m := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [count,List.countP_cons] at ih ⊢; split <;> omega
  | cons_cons a _ ih => simp only [count,List.countP_cons] at ih ⊢; split <;> omega

theorem clip_order {xs ys : List Nat} (h : xs.Sublist ys) (p a : Nat) : clipped p a xs≤clipped p a ys := by
  have E := Nat.mul_le_mul_left δScale (Nat.mul_le_mul_left (p-1)
    (Nat.add_le_add (Nat.mul_le_mul_left p (count_order h p)) (count_order h (p^2))))
  have L := Nat.sub_le_sub_right (Nat.mul_le_mul_left δScale (Nat.mul_le_mul_right (p^2) h.length_le)) (a*den p)
  unfold clipped excluded hinge; omega

private theorem extend_order (p : Nat) (xs : List Nat) {i j : Nat} (le : i≤j) :
    (extend p xs i).Sublist (extend p xs j) := by
  induction le with
  | refl => exact List.Sublist.refl _
  | step h ih => exact ih.trans (List.sublist_append_left ..)

private theorem expectation_clip (bs : List PrimeStage) (p a : Nat) {xs ys : List Nat} (h : xs.Sublist ys) :
    expectation bs (fun l => (clipped p a l:Rat)) xs ≤ expectation bs (fun l => (clipped p a l:Rat)) ys := by
  induction bs generalizing xs ys with
  | nil => exact Rat.natCast_le_natCast.mpr (clip_order h p a)
  | cons b bs ih =>
    rw [expectation_step,expectation_step]; exact mass_mono (law_positive b) (fun e => ih (extend_sublist h _ _))

private theorem expect_nonneg (bs : List PrimeStage) (p a : Nat) (xs : List Nat) :
    0≤expectation bs (fun l => (clipped p a l:Rat)) xs := by
  induction bs generalizing xs with
  | nil => exact Rat.natCast_nonneg
  | cons b bs ih =>
    rw [expectation_step]
    have L := mass_mono (law_positive b) (f:=fun _ => 0) (fun e => ih (extend b.prime xs e))
    have Z := mass_mul_right (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun _ => 1) 0
    simp only [Rat.mul_zero] at Z; rwa [Z] at L

def levels (p n limit : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if n*p≤limit then 1+levels p (n*p) limit k else 0

/-- Each child represents all larger true exponents when its retained product
would otherwise pass the chosen cutoff. A zero-weight subtree costs zero. -/
def tree (p a limit : Nat) : List (Nat × Nat) → Nat → List Nat → Nat → Nat
  | [],_,ds,w => w*clipped p a ds
  | (q,c)::ks,n,ds,w =>
    if w=0 then 0 else
      let k := min 60 (levels q n limit 60)
      let children := foldBranch q c w k id
      (children.map (fun cw => tree p a limit ks (n*q^cw.1) (extend q ds cw.1) cw.2)).sum

private theorem map_cast (xs : List α) (f : α → Nat) :
    (((xs.map f).sum : Nat):Rat)=(xs.map (fun x => (f x:Rat))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]

theorem tree_sound (p a limit : Nat) (bs : List PrimeStage)
    (stages : ∀ b∈bs,60≤b.depth ∧ b.δ=(((R4.caps b.prime).val : Nat):Rat)/10000)
    (n w : Nat) (ds : List Nat) :
    (tree p a limit (bs.map StrikeGrid.schedulePair) n ds w:Rat) ≤
      (w:Rat)*expectation bs (fun l => (clipped p a l:Rat)) ds := by
  induction bs generalizing n w ds with
  | nil => simp [tree,expectation]
  | cons b bs ih =>
    obtain ⟨depth,cap⟩ := stages b (by simp)
    let q := b.prime
    let c := (R4.caps q).val
    let k := min 60 (levels q n limit 60)
    let F (e : Nat) := expectation bs (fun l => (clipped p a l:Rat)) (extend q ds e)
    let cs := foldBranch q c w k id
    let t (ew : Nat × Nat) := tree p a limit (bs.map StrikeGrid.schedulePair) (n*q^ew.1) (extend q ds ew.1) ew.2
    have H (ew : Nat × Nat) : (t ew:Rat)≤(ew.2:Rat)*F ew.1 :=
      ih (fun z hz => stages z (by simp [hz])) _ _ _
    have cut := foldBranch_sound (w:=w) (k:=k) b (Nat.le_of_lt_succ (R4.caps q).isLt) cap
      (Nat.le_trans (Nat.min_le_left ..) (by omega)) id F (fun e => expect_nonneg ..)
    have larger := mass_mono (law_positive b) (fun e => expectation_clip bs p a (extend_order q ds (Nat.min_le_left e k)))
    have upper := Rat.mul_le_mul_of_nonneg_left larger (Rat.natCast_nonneg (a:=w))
    rw [expectation_step]
    change _ ≤ (w:Rat)*mass _ F
    by_cases zero : w=0
    · simp [List.map_cons,StrikeGrid.schedulePair,tree,zero,Rat.zero_mul]
    · simp only [List.map_cons,StrikeGrid.schedulePair,tree,ite_eq_right zero]
      change (↑((cs.map t).sum) : Rat) ≤ _
      rw [map_cast]
      have S := FixedLaw.sum_bound (l:=cs) (fun ew _ => H ew)
      exact Rat.le_trans S (Rat.le_trans cut upper)

end CoveringSystems.Census
