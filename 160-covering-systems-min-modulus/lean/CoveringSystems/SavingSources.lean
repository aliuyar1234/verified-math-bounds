import CoveringSystems.SavingLoads

namespace CoveringSystems.SavingLedger.Core
open DivisorModel

def loadCheck (primes : List Nat) (b : PrimeStage) (a : Nat) (r : Table) (u : Nodes) (i : Nat) :=
  if r.key i*b.prime<13225 then
    paths primes.reverse (r.key i) (fun ds => densityCheck b ds (endpoints b.prime a (u.low i) (u.high i)))
  else saturationAt b.prime a r u i

def Responses (primes : List Nat) (b : PrimeStage) (bs : List PrimeStage) (r : Table) (u : Nodes) :=
  ∀ i,i<r.size → 0<u.response i → ∀ ds,History primes (r.key i) ds → Response b bs ds (u.response i)

theorem from_responses {ps : List Nat} (primes : ps.all (fun q => decide (2≤q))=true)
    (b0 : PrimeStage) {H a : Nat} {bs : List PrimeStage} {r : Table} {u : Nodes}
    (depth : 60≤H) (cap : b0.δ=(a:Rat)/10000)
    (base : saturatedCheck b0.prime a=true) (all : Census.Summary.rangeOK (loadCheck ps b0 a r u) 0 r.size=true)
    (responses : Responses ps (Early.resetDepth H b0) bs r u) : Sources ps (Early.resetDepth H b0) bs a r u := by
  let b := Early.resetDepth H b0
  have large (q : Nat) (hq : q∈ps) := of_decide_eq_true (List.all_eq_true.mp primes q hq)
  have sat (i : Nat) (hi : i<r.size) : saturationAt b.prime a r u i=true := by
    change saturationAt b0.prime a r u i=true
    have test := Census.Summary.each all i hi
    by_cases small : r.key i*b0.prime<13225
    · exact decide_eq_true (Or.inl small)
    · simpa only [loadCheck,ite_eq_right small] using test
  apply all_sources (b:=b) cap base _ _
  · unfold Census.Summary.rangeOK
    apply List.all_eq_true.mpr; intro i hi; exact sat i (by have := (List.mem_range'_1.mp hi).2; omega)
  · intro i hi small ds h
    have ok := Census.Summary.each all i hi
    change r.key i*b0.prime<13225 at small
    rw [loadCheck,ite_eq_left small] at ok
    have below : r.key i<13225 := by
      have := Nat.mul_le_mul_left (r.key i) (Nat.le_of_lt b0.oneLt); omega
    have testing := paths_sound h large below _ ok
    change densityCheck b ds (endpoints b.prime a (u.low i) (u.high i))=true at testing
    apply local_of_check (b:=b) depth (h.pos (fun q hq => Nat.lt_of_lt_of_le (by decide : 0<2) (large q hq))).2 testing
    by_cases zero : u.response i=0
    · rw [zero]; exact Rat.mul_nonneg (Rat.natCast_nonneg (a:=A)) (positive_increment 13225 b bs ds)
    · exact responses i hi (by omega) ds h

end CoveringSystems.SavingLedger.Core
