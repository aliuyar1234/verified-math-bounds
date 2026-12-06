import CoveringSystems.CensusGain
import CoveringSystems.LowerEvolution

namespace CoveringSystems.Census
open Rough DivisorModel FixedLaw

structure State where
  height : Nat
  first : Nat
  second : Nat
  core : List Nat

def Matches (p : Nat) (x : State) (ds : List Nat) : Prop :=
  x.height ≤ ds.length ∧ x.first ≤ count ds p ∧ x.second ≤ count ds (p^2) ∧ x.core.Sublist ds

def next (p r cap : Nat) (x : State) (e : Nat) : State :=
  ⟨min cap (x.height*(e+1)),x.first+(if e=0 then 0 else count x.core (r*p)),x.second,x.core⟩

private theorem count_mono {xs ys : List Nat} (h : xs.Sublist ys) (m : Nat) :
    count xs m≤count ys m := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [count,List.countP_cons] at ih ⊢; split <;> omega
  | cons_cons a _ ih => simp only [count,List.countP_cons] at ih ⊢; split <;> omega

private theorem first_layer (r e : Nat) (ds : List Nat) (he : e≠0) :
    (ds++ds.map (·*r)).Sublist (extend r ds e) := by
  cases e with
  | zero => contradiction
  | succ e =>
    induction e with
    | zero => simp [extend]
    | succ e ih =>
      exact (ih (Nat.succ_ne_zero _)).trans (List.sublist_append_left ..)

private theorem count_layer (p r : Nat) (ds : List Nat) :
    count (ds++ds.map (·*r)) p=count ds p+count ds (r*p) := by
  simp [count,List.countP_append,List.countP_map,Function.comp_def,Nat.mul_assoc]

theorem next_matches (p r cap : Nat) {x ds} (h : Matches p x ds) (e : Nat) :
    Matches p (next p r cap x e) (extend r ds e) := by
  obtain ⟨hh,h1,h2,hc⟩ := h
  have sub := sublist_extend ds r e
  refine ⟨?_,?_,Nat.le_trans h2 (count_mono sub _),hc.trans sub⟩
  · rw [length_extend]; exact Nat.le_trans (Nat.min_le_right ..) (Nat.mul_le_mul_right _ hh)
  · by_cases he : e=0
    · simpa [next,he,extend] using h1
    · have extra := count_mono hc (r*p)
      have both := count_mono (first_layer r e ds he) p
      rw [count_layer] at both
      exact Nat.le_trans (by simpa [next,he] using Nat.add_le_add h1 extra) both

theorem rough_evolve {p a k cap : Nat} (b : PrimeStage)
    (ha : a≤5000) (hs : b.δ=(a : Rat)/10000) (hk : k≤b.depth+1)
    {bs : List PrimeStage} {xs : Ledger State} (initial : Represents bs xs (Matches p)) :
    Represents (bs++[b]) (evolve b.prime a k (next p b.prime cap) xs) (Matches p) :=
  evolve_represents b ha hs hk initial _ _ (fun _ _ h e _ => next_matches p b.prime cap h e)

def payment (p a : Nat) (x : State) := gain p a x.height (p*x.first+x.second) 1

theorem ledger_credit {p a : Nat} {pre : List PrimeStage} {xs : Ledger State}
    (h : Represents pre xs (Matches p)) :
    integrate xs (fun x => (payment p a x : Rat)) ≤ (FixedLaw.scale : Rat)*
      expectation pre (fun ds => (clipped p a ds : Rat)) [1] := by
  apply h _ _ (fun _ => Rat.natCast_nonneg) (fun _ => Rat.natCast_nonneg)
  intro x ds h
  apply Rat.natCast_le_natCast.mpr
  apply gain_le_clipped
  · simpa using h.1
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left p h.2.1) h.2.2.1)

end CoveringSystems.Census
