import CoveringSystems.SavingPermutation

namespace CoveringSystems.SavingLedger
open Core DivisorModel

def insertNatural (d : Nat) : List Nat → List Nat
  | [] => [d]
  | x::xs => if d≤x then d::x::xs else x::insertNatural d xs

def sortNaturals : List Nat → List Nat
  | [] => []
  | x::xs => insertNatural x (sortNaturals xs)

private theorem insert_perm (d : Nat) (xs : List Nat) : (insertNatural d xs).Perm (d::xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    rw [insertNatural]; split
    · exact List.Perm.refl _
    · exact (ih.cons x).trans (List.Perm.swap d x xs)

theorem sort_perm (xs : List Nat) : (sortNaturals xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons x xs ih => exact (insert_perm x (sortNaturals xs)).trans (ih.cons x)

theorem response_of_sorted {ps n ds basis} (history : History ps n ds) (primes : ∀ q∈ps,2≤q) (small : n<13225)
    (ok : paths ps.reverse n (fun xs => sortNaturals xs==basis)=true)
    (b : PrimeStage) (bs : List PrimeStage) (v : Nat) (pay : Response b bs basis v) : Response b bs ds v := by
  have eq := beq_iff_eq.mp (paths_sound history primes small (fun xs => sortNaturals xs==basis) ok)
  have perm:=sort_perm ds
  rw [eq] at perm; exact (response_same (same_of_perm perm) _ _ _).mp pay

end CoveringSystems.SavingLedger
