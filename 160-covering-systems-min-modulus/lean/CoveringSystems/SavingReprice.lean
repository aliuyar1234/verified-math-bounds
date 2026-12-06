import CoveringSystems.SavingTerminalHeights
import CoveringSystems.SavingSources

namespace CoveringSystems.SavingLedger.Core
open DivisorModel Census.Summary

def withReply (u : Nodes) (reply : Nat → Nat) : Nodes := {u with response:=reply}

def priceTest (p a : Nat) (r next : Table) (u : Nodes) (i : Nat) := decide
  (r.value i≤step D (endpoints p a (u.low i) (u.high i))
    (quote next (child u i 0)) (positives p (fun e => quote next (child u i e)) 0 (u.count i)) (u.response i))

theorem replace_prices {p a r next u} (original : rangeOK (check p a r next u) 0 r.size=true)
    (v future reply : Nat → Nat)
    (new : rangeOK (priceTest p a (withValues r v) (withValues next future) (withReply u reply)) 0 r.size=true) :
    rangeOK (check p a (withValues r v) (withValues next future) (withReply u reply)) 0 r.size=true := by
  apply List.all_eq_true.mpr; intro i hi
  have pos : i<r.size := by have := (List.mem_range'_1.mp hi).2; omega
  exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp (each original i pos)).1,each new i pos⟩

theorem replace_loads {ps b a r u} (original : rangeOK (loadCheck ps b a r u) 0 r.size=true)
    (v reply : Nat → Nat) (lower : ∀ i,reply i≤u.response i) :
    rangeOK (loadCheck ps b a (withValues r v) (withReply u reply)) 0 r.size=true := by
  apply List.all_eq_true.mpr; intro i hi
  have ok:=each original i (by have := (List.mem_range'_1.mp hi).2; omega)
  unfold loadCheck at ok
  change (if r.key i*b.prime<13225 then paths ps.reverse (r.key i) (fun ds => densityCheck b ds (endpoints b.prime a (u.low i) (u.high i)))
    else saturationAt b.prime a (withValues r v) (withReply u reply) i)=true
  by_cases small : r.key i*b.prime<13225
  · rw [ite_eq_left small] at ok ⊢; exact ok
  · rw [ite_eq_right small] at ok ⊢
    rcases of_decide_eq_true ok with done|⟨L,U,Z⟩
    · contradiction
    · exact decide_eq_true (Or.inr ⟨L,U,Nat.eq_zero_of_le_zero (Z ▸ lower i)⟩)

end CoveringSystems.SavingLedger.Core
