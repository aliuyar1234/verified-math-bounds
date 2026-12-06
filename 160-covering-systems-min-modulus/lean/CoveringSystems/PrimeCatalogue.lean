import CoveringSystems.Frozen

namespace CoveringSystems.R4
open PrimeIndex

/-- Beyond the small divisors, a single greatest common divisor detects primality for a whole block. -/
theorem prime_iff_coprime {n k : Nat} (hn : k < n) (hl : 2 ≤ n) (hu : n < (k+1)*(k+1)) :
    IsPrime n ↔ n.Coprime (factorial k) := by
  constructor
  · intro hp; exact coprime_factorial hp hn
  · intro hc
    refine ⟨hl,?_⟩
    intro d hd
    by_cases h1 : d=1
    · exact Or.inl h1
    · right
      obtain ⟨t,ht⟩ := hd
      by_cases he : t=1
      · simpa [he] using ht.symm
      · have dpos : 0 < d := by by_cases d=0 <;> simp_all <;> omega
        have tpos : 0 < t := by by_cases t=0 <;> simp_all <;> omega
        have hmin : d ≤ k ∨ t ≤ k := by
          by_cases h : d ≤ k
          · exact Or.inl h
          · by_cases h' : t ≤ k
            · exact Or.inr h'
            · have := Nat.mul_le_mul (show k+1 ≤ d by omega) (show k+1 ≤ t by omega); omega
        have hcop := Nat.gcd_eq_one_iff.mp hc
        rcases hmin with h | h
        · exact False.elim (h1 (hcop d (ht ▸ Nat.dvd_mul_right ..) (divisor_factorial dpos h)))
        · exact False.elim (he (hcop t (ht ▸ Nat.dvd_mul_left ..) (divisor_factorial tpos h)))

private def smallProduct : Nat := 651882155326212417858147094237849542681860050212687135153517004038579013464728372119714602035004329466671572234845662510945166715997461762829722280970763586242215464697433513556842598937613152329728175025413688250237120666642182317870874022832174244983688993647106238831233625782334877590402070459102730430482577279254078711903789731062343047343050779911483314816506438268353868865512587825898442110487885948281897047501734653470476262470504898746699111962581109334906090985613083911047771291275517834988599582251798203333202665444224285464309335915638963608764271360748497246617600000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem product_eq : factorial 317 = smallProduct := by decide +kernel

def listed (n : Nat) := decide (0 < numerator n)

def checkPrime (n : Nat) := if n ≤ 317 then Schedule.primeTest n else decide (n.gcd smallProduct = 1)

theorem checkPrime_spec {n : Nat} (hn : n ≤ 100003) : checkPrime n = true ↔ IsPrime n := by
  by_cases h : n ≤ 317
  · simpa [checkPrime,h] using Schedule.primeTest_spec n
  · simp only [checkPrime,ite_eq_right h,decide_eq_true_eq,← product_eq]
    exact (prime_iff_coprime (by omega : 317 < n) (by omega) (by omega)).symm

def checkBlock (start len : Nat) := (List.range' start len).all fun p => listed p == checkPrime p

theorem check_append (lo a b : Nat) : checkBlock lo (a+b) = (checkBlock lo a && checkBlock (lo+a) b) := by
  unfold checkBlock; rw [← List.range'_append (m := a) (n := b),Nat.one_mul,List.all_append]

end CoveringSystems.R4
