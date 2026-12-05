import Dobrowolski.PrimeCountingData

namespace Dobrowolski.PrimeCounting

open Finset

def binaryLog (a b : ℕ) := (a^4/b^4).log2

def indexTest (i p : ℕ) : Bool :=
  let j := binaryLog i 1
  let v := binaryLog (693*j) 4000
  decide (i*694*(j+1) ≤ 4988*p ∧ (100 ≤ i → 40000*p+11*i*2600 ≤ 11*i*(693*(j+v))))

def indexPrime (p : ℕ) : Bool := decide (p ≤ 100000) && Certificates.primeTest p

def indexScan : ℕ → ℕ → ℕ → Option ℕ
  | 0, l, i => if indexPrime l then (if indexTest (i+1) l then some (i+1) else none) else some i
  | k+1, l, i => (indexScan k l i).bind (indexScan k (l+2^k))

def indexCount (a : ℕ) := Nat.count (fun t => indexPrime t = true) a

theorem indexScan_sound (k l i j : ℕ) (h : indexScan k l i=some j) (hi : i=indexCount l) :
    j=indexCount (l+2^k) ∧ ∀ p, l ≤ p → p < l+2^k → indexPrime p=true → indexTest (indexCount (p+1)) p=true := by
  induction k generalizing l i j with
  | zero =>
    subst i
    have hc : indexCount (l+1)=indexCount l+(if indexPrime l=true then 1 else 0) := Nat.count_succ _ _
    by_cases ha : indexPrime l=true
    · simp [ha] at hc
      simp only [indexScan,ha,ite_true] at h
      split at h
      · rename_i ht
        simp only [Option.some.injEq] at h
        refine ⟨by simpa only [pow_zero,h] using hc.symm,?_⟩
        intro p hp hp' _
        have hh : p=l := by simp only [pow_zero] at hp'; omega
        subst p
        simpa only [hc] using ht
      · contradiction
    · simp [ha] at hc
      have hf : indexPrime l = false := Bool.eq_false_iff.mpr ha
      have hj : indexCount l=j := by simpa [indexScan,hf] using h
      refine ⟨by simpa only [pow_zero,hj] using hc.symm,?_⟩
      intro p hp hp' hh
      have he : p=l := by simp only [pow_zero] at hp'; omega
      exact False.elim (ha (he ▸ hh))
  | succ k ih =>
    cases h₁ : indexScan k l i with
    | none => simp [indexScan,h₁] at h
    | some m =>
      have h₂ : indexScan k (l+2^k) m = some j := by simpa only [indexScan,h₁,Option.bind_some] using h
      obtain ⟨hm,hs₁⟩ := ih _ _ _ h₁ hi
      obtain ⟨hj,hs₂⟩ := ih _ _ _ h₂ hm
      have he : l+2^(k+1)=l+2^k+2^k := by ring
      rw [he]
      exact ⟨hj,fun p hp hp' => if h : p<l+2^k then hs₁ _ hp h else hs₂ _ (by omega) hp'⟩

end Dobrowolski.PrimeCounting
