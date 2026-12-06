import CoveringSystems.SavingComputedCore
import CoveringSystems.SavingBitTerminal

noncomputable section
namespace CoveringSystems.SavingLedger.Computed
open DivisorModel Census.Summary Core Core.Calculated FarBand ProfileCell.Sparse RoughStage.WordCounts
open RoughStage.DivisorBits.Catalogue

def mixedPrices (smooth : Nat→Nat) (g : Grid) (row : Columns) : TerminalBound :=
  ⟨smooth,fun h=>1024*g.gain row.gains h⟩

private abbrev primes : List Nat := [2,3,5,7,11,13,17,19,23]
private theorem primes_prime (p : Nat) (hp : p∈primes) : PrimeIndex.IsPrime p :=
  (Schedule.primeTest_spec p).mp (List.all_eq_true.mp (show primes.all Schedule.primeTest=true from by decide +kernel) p hp)
private theorem primes_order : primes.Pairwise (·<·) := by decide +kernel
private theorem primes_small (p : Nat) (hp : p∈primes) : p<29 :=
  of_decide_eq_true (List.all_eq_true.mp (show primes.all (fun q=>decide (q<29))=true from by decide +kernel) p hp)

/-- Join a sparse bank and the height fallback to the 220 early responses. -/
theorem mixed_valid {H width : Nat} {labels smooth mask address : Nat→Nat} {g : Grid} {row : Columns} {book : Book}
    (limit : book.domain.limit≤456) (rates : ∀ i, i≤book.domain.limit → get book.domain.rates i<16384)
    (broad : Broad.Valid g (R4.between 28 300000000 H) 29 row)
    (bank : book.Valid labels width 29 (R4.between 28 300000000 H))
    (checked : rangeOK (mixedCheck primes g row (withValues Terminal.table smooth) book mask address) 0 Terminal.table.size=true) :
    (mixedPrices smooth g row).Valid H := by
  unfold TerminalBound.Valid mixedPrices
  rw [tail_eq]
  exact ⟨mixedTerminal _ g row book mask address primes_prime primes_order primes_small limit rates broad bank checked,
    beyond_terminal primes_prime primes_order primes_small broad⟩

theorem cover_of_mixed_prices {labels smooth mask address : Nat→Nat} {width : Nat} {g : Grid} {row : Columns} {book : Book}
    (limit : book.domain.limit≤456) (rates : ∀ i, i≤book.domain.limit → get book.domain.rates i<16384)
    (broad : ∀ H, 300000000≤H → Broad.Valid g (R4.between 28 300000000 H) 29 row)
    (bank : ∀ H, 300000000≤H → book.Valid labels width 29 (R4.between 28 300000000 H))
    (checked : rangeOK (mixedCheck primes g row (withValues Terminal.table smooth) book mask address) 0 Terminal.table.size=true)
    (enough : 382242994889741<priceFrom (mixedPrices smooth g row))
    (S : List (Nat × Int)) (hmod : ∀ p ∈ S, 1 < p.1) (hdist : (S.map Prod.fst).Nodup)
    (hcov : ∀ n : Int, ∃ p ∈ S, (p.1 : Int) ∣ (n - p.2)) : ∃ p ∈ S, p.1 ≤ 13224 :=
  cover_of_priceFrom (fun H h=>mixed_valid limit rates (broad H h) (bank H h) checked) enough S hmod hdist hcov

end CoveringSystems.SavingLedger.Computed
