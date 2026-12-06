import CoveringSystems.InitialPrimes

namespace CoveringSystems.PrimeCount
open PrimeIndex

/-- Count a decidable property on the positive integers through n. -/
def tally (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => tally f n + (f (n+1)).toNat

def pi := tally Schedule.primeTest

def free (k n : Nat) := (List.range (k+1)).all fun p => !Schedule.primeTest p || !(decide (p ∣ n))

def phi (n k : Nat) := tally (free k) n

theorem free_iff (k n : Nat) :
    free k n=true ↔ ∀ p, p ≤ k → IsPrime p → ¬p ∣ n := by
  simp only [free,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · intro h p hk hp; exact (h p (by omega)).resolve_left (by simp [(Schedule.primeTest_spec _).mpr hp])
  · intro h p hk
    cases he : Schedule.primeTest p with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h p (by omega) ((Schedule.primeTest_spec _).mp he))

theorem phi_zero (n : Nat) : phi n 0=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hz : free 0 (n+1) = true := (free_iff ..).mpr (by intro p hp h; have := h.two; omega)
    simp only [phi,tally,hz,Bool.toNat_true] at ih ⊢; omega

theorem free_prime_mul {p : Nat} (hp : IsPrime p) (x : Nat) :
    free (p-1) (p*x) = free (p-1) x := by
  apply Bool.eq_iff_iff.mpr
  rw [free_iff,free_iff]
  constructor
  · intro h q hq hpr hd; exact h q hq hpr (Nat.dvd_trans hd (Nat.dvd_mul_left ..))
  · intro h q hq hpr hd
    exact h q hq hpr ((distinct_coprime hpr hp (by have := hp.two; omega)).dvd_of_dvd_mul_left hd)

theorem free_next (k n : Nat) :
    free (k+1) n = (free k n && (!Schedule.primeTest (k+1) || !(decide ((k+1) ∣ n)))) := by
  unfold free; rw [List.range_succ,List.all_append]; simp

/-- Legendre sieving, including the case where the next integer is composite. -/
theorem phi_next (n k : Nat) : phi n (k+1) =
    if Schedule.primeTest (k+1) then phi n k - phi (n/(k+1)) k else phi n k := by
  by_cases hp : Schedule.primeTest (k+1)=true
  · rw [ite_eq_left hp]
    suffices eq : phi n (k+1)+phi (n/(k+1)) k=phi n k by omega
    induction n with
    | zero => simp [phi,tally]
    | succ n ih =>
      rw [show phi (n+1) (k+1)=phi n (k+1)+(free (k+1) (n+1)).toNat from rfl,free_next,hp]
      change _ = phi n k+(free k (n+1)).toNat
      by_cases h : k+1 ∣ n+1
      · rw [Nat.succ_div_of_dvd h]
        have he := Nat.mul_div_cancel' h
        have hf := free_prime_mul ((Schedule.primeTest_spec _).mp hp) ((n+1)/(k+1))
        rw [Nat.add_one_sub_one,he,Nat.succ_div_of_dvd h] at hf
        change _+ (phi (n/(k+1)) k + (free k (n/(k+1)+1)).toNat) = _
        rw [← hf]; simp [h]; omega
      · rw [Nat.succ_div_of_not_dvd h]; simp [h]; omega
  · rw [ite_eq_right hp]
    have hfalse : Schedule.primeTest (k+1)=false := by cases he : Schedule.primeTest (k+1) <;> simp_all
    induction n with
    | zero => rfl
    | succ n ih =>
      change phi n (k+1)+(free (k+1) (n+1)).toNat=phi n k+(free k (n+1)).toNat
      rw [ih,free_next,hfalse]; simp

private theorem prime_divisor (m : Nat) (hm : 2 ≤ m) : ∃ q, IsPrime q ∧ q ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : IsPrime m
    · exact ⟨m,h,Nat.dvd_refl _⟩
    have hh : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
      apply Classical.byContradiction; intro hn
      exact h ⟨hm,fun d hd => Classical.or_iff_not_imp_left.mpr (fun h1 => Classical.byContradiction (fun h2 => hn ⟨d,hd,h1,h2⟩))⟩
    obtain ⟨d,hd,h1,hl⟩ := hh
    have hpos : 0 < d := by by_cases d=0 <;> simp_all <;> omega
    obtain ⟨q,hq,hq'⟩ := ih d (by have := Nat.le_of_dvd (by omega : 0 < m) hd; omega) (by omega)
    exact ⟨q,hq,Nat.dvd_trans hq' hd⟩

theorem below_square {k n : Nat} (hn : 0 < n) (hu : n < (k+1)^2) :
    free k n=true ↔ n=1 ∨ (k<n ∧ IsPrime n) := by
  rw [free_iff]
  constructor
  · intro h
    by_cases h1 : n=1
    · exact Or.inl h1
    · have large (d : Nat) (hd : d ∣ n) (hl : 2 ≤ d) : k < d := by
        obtain ⟨q,hq,hqd⟩ := prime_divisor d hl
        have hle := Nat.le_of_dvd (by omega : 0 < d) hqd
        apply Classical.byContradiction; intro hc
        exact h q (by omega) hq (Nat.dvd_trans hqd hd)
      refine Or.inr ⟨large n (Nat.dvd_refl _) (by omega),⟨by omega,?_⟩⟩
      intro d hd
      by_cases hs : d=1
      · exact Or.inl hs
      · right
        obtain ⟨t,ht⟩ := hd
        by_cases he : t=1
        · simpa [he] using ht.symm
        · have hd0 : 0 < d := by by_cases d=0 <;> simp_all <;> omega
          have ht0 : 0 < t := by by_cases t=0 <;> simp_all <;> omega
          have hd := large d (ht ▸ Nat.dvd_mul_right ..) (by omega)
          have hh := large t (ht ▸ Nat.dvd_mul_left ..) (by omega)
          have bound := Nat.mul_le_mul hd hh; rw [← ht,← Nat.pow_two] at bound; exact False.elim ((Nat.not_le_of_lt hu) bound)
  · rintro (rfl | ⟨hk,hp⟩) p hl hq hd
    · have := Nat.le_of_dvd (by decide : 0<1) hd; have := hq.two; omega
    · rcases hp.divisors p hd with h1|he <;> have := hq.two <;> omega

theorem free_small {n k : Nat} (h : n ≤ k) : phi n k = min 1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hl : n+1 < (k+1)^2 := by have := Nat.mul_le_mul (Nat.le_refl (k+1)) (by omega : 1 ≤ k+1); rw [← Nat.pow_two,Nat.mul_one] at this; omega
    have hh := below_square (Nat.succ_pos n) hl
    change phi n k+(free k (n+1)).toNat = _
    rw [ih (by omega)]
    cases n with
    | zero => rw [hh.mpr (Or.inl rfl)]; rfl
    | succ n =>
      have hz : free k (n+1+1)=false := by cases he : free k (n+1+1) <;> first | rfl | have := hh.mp he; omega
      rw [hz]; simp

/-- When all surviving composite pairs are too large, the rank table gives the count directly. -/
theorem phi_square {n k : Nat} (hk : k ≤ n) (hn : 0 < k) (hu : n < (k+1)^2) : phi n k + pi k = 1+pi n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : k=n+1
    · subst k; rw [free_small (Nat.le_refl _)]; simp
    · have H := ih (by omega) (by omega)
      have hh := below_square (Nat.succ_pos n) hu
      have hb : free k (n+1) = Schedule.primeTest (n+1) := by
        apply Bool.eq_iff_iff.mpr
        rw [hh,Schedule.primeTest_spec]
        constructor
        · rintro (h | ⟨_,h⟩) <;> first | omega | exact h
        · intro h; exact Or.inr ⟨by omega,h⟩
      change phi n k+(free k (n+1)).toNat+pi k=1+(pi n+(Schedule.primeTest (n+1)).toNat)
      rw [hb]; omega

end CoveringSystems.PrimeCount
