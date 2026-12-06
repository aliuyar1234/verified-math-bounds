import CoveringSystems.SavingBatch

namespace CoveringSystems.SavingLedger
open DivisorModel PrimeStage Core

theorem same_of_perm {xs ys : List Nat} (perm : xs.Perm ys) : SameDivisors xs ys := by
  intro f; induction perm with
  | nil => rfl
  | cons a _ ih => simp only [linearValue,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]
  | swap x y xs => simp only [linearValue,List.map_cons,List.sum_cons]; grind only
  | trans _ _ left right => exact left.trans right

theorem response_same {xs ys : List Nat} (same : SameDivisors xs ys) (b : PrimeStage) (bs : List PrimeStage) (v : Nat) :
    Response b bs xs v ↔ Response b bs ys v := by
  unfold Response; rw [scalar_same same]
  have masses := mass_congr (Exponent.positiveLaw b.u b.depth) (fun e => scalar_same (same_extend same b.prime e) 13225 bs)
  rw [masses]

def sortedCore (ds : List Nat) := ds.mergeSort (fun a b => decide (a≤b))

theorem response_of_normal {ps n ds basis} (history : History ps n ds) (primes : ∀ q∈ps,2≤q) (small : n<13225)
    (ok : paths ps.reverse n (fun xs => sortedCore xs==basis)=true)
    (b : PrimeStage) (bs : List PrimeStage) (v : Nat) (pay : Response b bs basis v) : Response b bs ds v := by
  have eq := beq_iff_eq.mp (paths_sound history primes small (fun xs => sortedCore xs==basis) ok)
  have perm : (sortedCore ds).Perm ds := List.mergeSort_perm ds _
  rw [eq] at perm; exact (response_same (same_of_perm perm) _ _ _).mp pay

end CoveringSystems.SavingLedger
