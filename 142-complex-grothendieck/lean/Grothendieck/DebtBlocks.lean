import Grothendieck.RoundedDebt

open Finset
namespace Grothendieck.Harmonic

def debtChunk (f : ℕ → ℚ) (start size : ℕ) := ∑ i∈range size,f (start+i)

theorem debtChunk_join {f : ℕ → ℚ} {s a b : ℕ} {u v : ℚ}
    (h : debtChunk f s a≤u) (h' : debtChunk f (s+a) b≤v) :
    debtChunk f s (a+b)≤u+v := by
  simpa only [debtChunk,sum_range_add,Nat.add_assoc] using add_le_add h h'

def roundedPrefixAt (r : Fin 17 → RoundedRow) (k : ℕ) := (roundedMix r (k+1)).bound

def tailAt (r : Fin 17 → RoundedRow) (j : ℕ) : ℚ :=
  if h : j<17 then weight ⟨j,h⟩*(r ⟨j,h⟩).tail.bound else 0

set_option maxRecDepth 8192 in
theorem roundedDebt_chunks (r : Fin 17 → RoundedRow) :
    roundedDebt r=debtChunk (roundedPrefixAt r) 0 609+debtChunk (tailAt r) 0 17+
    609*(29/10^11)+(609*4+1440)/(compactGrid:ℚ) := by
  simp only [roundedDebt,debtChunk,Nat.zero_add,roundedPrefixAt]
  have ht : (∑ i,weight i*(r i).tail.bound)=∑ j∈range 17,tailAt r j := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    simp [tailAt,i.isLt]
  rw [ht]

end Grothendieck.Harmonic
