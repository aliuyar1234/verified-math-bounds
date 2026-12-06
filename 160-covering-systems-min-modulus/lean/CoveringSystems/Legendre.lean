import CoveringSystems.PrimeRank
import CoveringSystems.FiniteCut


namespace CoveringSystems.PrimeCount

/-- Legendre recursion with the small exact rank table as a terminal case. -/
def fastPhi : Nat → Nat → Nat
  | 0,n => n
  | k+1,n =>
    if n ≤ k+1 then min 1 n
    else if n ≤ 100003 ∧ n < (k+2)^2 then 1+rank n-rank (k+1)
    else if R4.listed (k+1) then fastPhi k n-fastPhi k (n/(k+1)) else fastPhi k n

theorem fastPhi_correct {k : Nat} (hk : k ≤ 100003) (n : Nat) : fastPhi k n = phi n k := by
  induction k generalizing n with
  | zero => exact (phi_zero n).symm
  | succ k ih =>
    rw [fastPhi]
    split
    · exact (free_small (by assumption)).symm
    · rename_i h
      split
      · rename_i hh
        obtain ⟨hl,hu⟩ := hh
        rw [rank_correct hl,rank_correct hk]
        have := phi_square (k := k+1) (by omega : k+1 ≤ n) (by omega) hu
        omega
      · have hb : R4.listed (k+1)=Schedule.primeTest (k+1) :=
          Bool.eq_iff_iff.mpr ((R4.initial_prime_catalogue hk).trans (Schedule.primeTest_spec _).symm)
        rw [hb,phi_next]; split <;> simp only [ih (by omega)]

def strike (n k : Nat) : Nat := if R4.listed k then fastPhi (k-1) (n/k) else 0

def strikeBlock (n lo len : Nat) (atLo : Nat) : Nat :=
  (List.range' lo len).foldl (fun x k => x-strike n k) atLo

theorem strike_append (n lo a b s : Nat) : strikeBlock n lo (a+b) s =
    strikeBlock n (lo+a) b (strikeBlock n lo a s) := by
  unfold strikeBlock
  rw [← List.range'_append (m := a) (n := b),Nat.one_mul,List.foldl_append]

theorem strike_correct (n lo len : Nat) (h : lo+len ≤ 100003) :
    strikeBlock n (lo+1) len (phi n lo)=phi n (lo+len) := by
  induction len generalizing lo with
  | zero => rfl
  | succ len ih =>
    have he : phi n lo-strike n (lo+1)=phi n (lo+1) := by
      have hb : R4.listed (lo+1)=Schedule.primeTest (lo+1) :=
        Bool.eq_iff_iff.mpr ((R4.initial_prime_catalogue (by omega)).trans (Schedule.primeTest_spec _).symm)
      rw [phi_next,strike,hb]; split
      · rw [Nat.add_one_sub_one,fastPhi_correct (by omega)]
      · exact Nat.sub_zero _
    have hl := ih (lo+1) (by omega)
    simp only [strikeBlock,List.range'_succ,List.foldl_cons,he] at hl ⊢
    simpa only [Nat.add_assoc,Nat.add_comm 1] using hl

theorem finiteStage_count (N H : Nat) : (R4.finiteStages N H).length = pi N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold R4.finiteStages at ih ⊢
    rw [List.range_succ,List.filterMap_append,List.length_append,ih]
    change _ = pi N+(Schedule.primeTest (N+1)).toNat
    cases he : Schedule.primeTest (N+1) <;> simp [Schedule.entry,he]

end CoveringSystems.PrimeCount
