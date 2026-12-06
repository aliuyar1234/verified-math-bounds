import Std

namespace CoveringSystems.PrimeIndex

/-- The irreducibility condition on a positive integer prime. -/
structure IsPrime (p : Nat) : Prop where
  two : 2 ≤ p
  divisors : ∀ d, d ∣ p → d = 1 ∨ d = p

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

def binom : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | a+1, b+1 => binom a (b+1) + binom (a+1) b

theorem factorial_binom (a b : Nat) : factorial a * factorial b * binom a b = factorial (a+b) := by
  induction a generalizing b with
  | zero => simp [factorial, binom]
  | succ a ia =>
    induction b with
    | zero => simp [factorial, binom]
    | succ b ib =>
      have hb : (a+1)+b = a+(b+1) := by omega
      rw [hb] at ib
      calc
        _ = (a+1)*(factorial a * factorial (b+1) * binom a (b+1)) +
            (b+1)*(factorial (a+1) * factorial b * binom (a+1) b) := by
              rw [binom, Nat.mul_add]; simp only [factorial]; ac_rfl
        _ = ((a+1)+(b+1)) * factorial (a+(b+1)) := by rw [ia, ib, ← Nat.add_mul]
        _ = _ := by change _ = ((a+1)+(b+1))*factorial ((a+1)+b); rw [hb]

theorem binom_upper (a b : Nat) : binom a b ≤ 2^(a+b) := by
  induction a generalizing b with
  | zero => simp [binom, Nat.one_le_two_pow]
  | succ a ia =>
    induction b with
    | zero => simp [binom, Nat.one_le_two_pow]
    | succ b ib =>
      have h := ia (b+1)
      have hb : (a+1)+b = a+(b+1) := by omega
      rw [hb] at ib
      calc
        _ = binom a (b+1) + binom (a+1) b := binom.eq_3 ..
        _ ≤ 2^(a+(b+1)) + 2^(a+(b+1)) := Nat.add_le_add h ib
        _ = 2^(((a+1)+b)+1) := by rw [Nat.pow_succ, hb]; omega
        _ = _ := rfl

theorem binom_pos (a b : Nat) : 0 < binom a b := by
  cases a with
  | zero => simp [binom]
  | succ a =>
    induction b with
    | zero => simp [binom]
    | succ b ih => rw [binom]; omega

private theorem small_coprime {p n : Nat} (hp : IsPrime p) (h0 : 0 < n) (hn : n < p) :
    p.Coprime n := by
  rcases hp.divisors _ (Nat.gcd_dvd_left p n) with h | h
  · exact h
  · have hh := Nat.gcd_dvd_right p n
    rw [h] at hh
    have := Nat.le_of_dvd h0 hh
    omega

theorem coprime_factorial {p n : Nat} (hp : IsPrime p) (hn : n < p) :
    p.Coprime (factorial n) := by
  induction n with
  | zero => simp [factorial]
  | succ n ih => exact (small_coprime hp (by omega) hn).mul_right (ih (by omega))

theorem divisor_factorial {d n : Nat} (hd : 0 < d) (hn : d ≤ n) : d ∣ factorial n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : d=n+1
    · subst d; exact Nat.dvd_mul_right ..
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left ..)

theorem distinct_coprime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    p.Coprime q := by
  rcases hp.divisors _ (Nat.gcd_dvd_left p q) with h | h
  · exact h
  · have hd := Nat.gcd_dvd_right p q
    rw [h] at hd
    rcases hq.divisors _ hd with h1 | h2
    · have := hp.two; omega
    · contradiction

private theorem prod_coprime {p : Nat} {ps : List Nat} (h : ∀ q ∈ ps, p.Coprime q) :
    p.Coprime ps.prod := by
  induction ps with
  | nil => simp
  | cons q qs ih => exact (h q (by simp)).mul_right (ih (fun r hr => h r (by simp [hr])))

private theorem prod_dvd {n : Nat} {ps : List Nat} (hP : ∀ p ∈ ps, IsPrime p) (hd : ps.Nodup)
    (hN : ∀ p ∈ ps, p ∣ n) : ps.prod ∣ n := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rcases List.nodup_cons.mp hd with ⟨hne, ht⟩
    have hp := hP p (by simp)
    have hs : ∀ q ∈ ps, IsPrime q := fun q hq => hP q (by simp [hq])
    have hcp : p.Coprime ps.prod := prod_coprime (fun q hq =>
      distinct_coprime hp (hs q hq) (fun he => hne (he ▸ hq)))
    exact hcp.mul_dvd_of_dvd_of_dvd (hN p (by simp)) (ih hs ht (fun q hq => hN q (by simp [hq])))

private theorem filter_split (ps : List Nat) (m : Nat) :
    ps.length = (ps.filter (· ≤ m)).length + (ps.filter (m < ·)).length := by
  induction ps with
  | nil => simp
  | cons p ps ih => by_cases hp : p ≤ m <;> simp [Nat.not_lt_of_ge, Nat.lt_of_not_ge, *] <;> omega

private theorem weighted_binom (a b : Nat) : binom a b * 2^b ≤ 3^(a+b) := by
  induction a generalizing b with
  | zero => simpa [binom] using Nat.pow_le_pow_left (by decide : 2 ≤ 3) b
  | succ a ia =>
    induction b with
    | zero => simp [binom]; exact Nat.one_le_pow _ _ (by decide)
    | succ b ib =>
      have hb : (a+1)+b = a+(b+1) := by omega
      have H := Nat.add_le_add (ia (b+1)) (Nat.mul_le_mul_right 2 ib)
      rw [hb] at H
      calc
        _ = binom a (b+1)*2^(b+1) + (binom (a+1) b*2^b)*2 := by
          rw [binom, Nat.add_mul, Nat.pow_succ]; ac_rfl
        _ ≤ _ := H
        _ = 3^(((a+1)+b)+1) := by rw [Nat.pow_succ, hb]; omega
        _ = _ := rfl

private theorem shell_product_bound (k : Nat) : binom (15*k) (15*k) * binom (5*k) (10*k) ≤ 2^(44*k) := by
  have h := weighted_binom (5*k) (10*k)
  rw [show 5*k+10*k = 15*k by omega] at h
  have hb := Nat.pow_le_pow_left (by decide : 3^15 ≤ 2^24) k
  have h5 : binom (5*k) (10*k) ≤ 2^(14*k) := by
    apply Nat.le_of_mul_le_mul_right (c := 2^(10*k)) _ (Nat.two_pow_pos _)
    rw [← Nat.pow_add, show 14*k+10*k = 24*k by omega]
    exact Nat.le_trans h (by simpa only [← Nat.pow_mul] using hb)
  have h15 := binom_upper (15*k) (15*k)
  have := Nat.mul_le_mul h15 h5
  rwa [← Nat.pow_add, show 15*k+15*k+14*k = 44*k by omega] at this

private theorem coprime_of_not_dvd {p n : Nat} (hp : IsPrime p) (h : ¬p ∣ n) : p.Coprime n := by
  rcases hp.divisors _ (Nat.gcd_dvd_left p n) with h1 | h2
  · exact h1
  · exact False.elim (h (h2 ▸ Nat.gcd_dvd_right p n))

private def stripped (p : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (if p ∣ n+1 then (n+1)/p else n+1) * stripped p n

private theorem split_factorial (p n : Nat) : factorial n = p^(n/p)*stripped p n := by
  induction n with
  | zero => simp [factorial, stripped]
  | succ n ih =>
    by_cases h : p ∣ n+1
    · have he := Nat.mul_div_cancel' h
      rw [factorial, ih, Nat.succ_div_of_dvd h, Nat.pow_succ, stripped, ite_eq_left h]
      calc
        (n+1)*(p^(n/p)*stripped p n) = (p*((n+1)/p))*(p^(n/p)*stripped p n) := by rw [he]
        _ = _ := by ac_rfl
    · rw [factorial, ih, Nat.succ_div_of_not_dvd h, stripped, ite_eq_right h]; ac_rfl

private theorem stripped_coprime {p n : Nat} (hp : IsPrime p) (hn : n < p*p) : p.Coprime (stripped p n) := by
  induction n with
  | zero => simp [stripped]
  | succ n ih =>
    apply Nat.Coprime.mul_right _ (ih (by omega))
    by_cases h : p ∣ n+1
    · rw [ite_eq_left h]
      have ho := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) h) (by have := hp.two; omega)
      exact small_coprime hp ho ((Nat.div_lt_iff_lt_mul (by have := hp.two; omega)).mpr hn)
    · rw [ite_eq_right h]; exact coprime_of_not_dvd hp h

private theorem carry {p a b : Nat} (hp : IsPrime p) (hs : a+b < p*p)
    (hc : a/p + b/p < (a+b)/p) : p ∣ binom a b := by
  let e := a/p+b/p
  let t := (a+b)/p-e
  have ht : 0 < t := by dsimp [t,e]; omega
  have he := factorial_binom a b
  rw [split_factorial p a, split_factorial p b, split_factorial p (a+b)] at he
  have heq : p^e * (stripped p a * stripped p b * binom a b) = p^e * (p^t * stripped p (a+b)) := by
    rw [← Nat.mul_assoc (p^e) (p^t), ← Nat.pow_add, show e+t=(a+b)/p by dsimp [e,t]; omega, ← he]
    dsimp [e]; rw [Nat.pow_add]; ac_rfl
  have hh := Nat.mul_left_cancel (Nat.pow_pos (by have := hp.two; omega)) heq
  have hhdiv : p ∣ stripped p a * stripped p b * binom a b := by
    rw [hh]
    cases he' : t with
    | zero => omega
    | succ n => rw [Nat.pow_succ]; exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)
  exact ((stripped_coprime hp (n := a) (by omega)).mul_right (stripped_coprime hp (n := b) (by omega))).dvd_of_dvd_mul_left hhdiv

private theorem shell_product_divisor {p k : Nat} (hp : IsPrime p) (hlo : 5*k < p) (hhi : p ≤ 30*k) :
    p ∣ binom (15*k) (15*k) * binom (5*k) (10*k) := by
  have hk : 0 < k := by have := hp.two; omega
  have hwide : 30*k < p*p := by
    have := Nat.mul_le_mul (show 5*k+1 ≤ p by omega) (show 6 ≤ p by omega)
    omega
  let q := 30*k/p
  have h15 : 15*k/p = q/2 := by
    dsimp [q]; rw [Nat.div_div_eq_div_mul, Nat.mul_comm p, ← Nat.div_div_eq_div_mul, show 30*k = 2*(15*k) by omega, Nat.mul_div_cancel_left _ (by decide)]
  have h10 : 10*k/p = q/3 := by
    dsimp [q]; rw [Nat.div_div_eq_div_mul, Nat.mul_comm p, ← Nat.div_div_eq_div_mul, show 30*k = 3*(10*k) by omega, Nat.mul_div_cancel_left _ (by decide)]
  have h1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by have := hp.two; omega)).mpr (by simpa using hhi)
  have h6 : q < 6 := (Nat.div_lt_iff_lt_mul (by have := hp.two; omega)).mpr (by omega)
  by_cases he : q/2+q/2 < q
  · apply Nat.dvd_trans _ (Nat.dvd_mul_right ..)
    apply carry hp (by omega)
    rw [h15, show 15*k+15*k=30*k by omega]; exact he
  · apply Nat.dvd_trans _ (Nat.dvd_mul_left ..)
    apply carry hp (by omega)
    rw [Nat.div_eq_of_lt hlo, h10, show 5*k+10*k=15*k by omega, h15]; omega

private theorem square_prod_lower {ps : List Nat} {b : Nat} (h : ∀ p ∈ ps, 2^b ≤ p^2) :
    2^(b*ps.length) ≤ ps.prod^2 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have ht := ih (fun q hq => h q (by simp [hq]))
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add, List.prod_cons, Nat.mul_pow]
    rw [Nat.mul_comm _ (2^b)]
    exact Nat.mul_le_mul (h p (by simp)) ht

private def groups (n : Nat) : Nat := (n+29)/30

private def sixthBound : List Nat → Nat → Nat
  | [], n => n
  | b::bs, n => sixthBound bs (5*groups n) + 88*groups n/b

private def validLevels : List Nat → Nat → Bool
  | [], _ => true
  | b::bs, n => 0 < b && 2^b ≤ (5*groups n)^2 && validLevels bs (5*groups n)

private theorem sixthBound_sound {ps : List Nat} (hd : ps.Nodup) {n m : Nat} (hm : m ≤ n)
    (hp : ∀ p ∈ ps, IsPrime p ∧ p ≤ n) {bs : List Nat} (hv : validLevels bs m) :
    ps.length ≤ sixthBound bs n := by
  induction bs generalizing ps n m with
  | nil =>
    have hs : ps ⊆ (List.range n).map Nat.succ := by
      intro p h
      have hh := hp p h
      have := hh.1.two
      exact List.mem_map.mpr ⟨p-1, List.mem_range.mpr (by omega), by omega⟩
    simpa [sixthBound] using hd.length_le_of_subset hs
  | cons b bs ih =>
    simp only [validLevels, Bool.and_eq_true, decide_eq_true_eq] at hv
    let k := groups n
    have hl : 5*groups m ≤ 5*k := by dsimp [k,groups]; omega
    have hu : n ≤ 30*k := by dsimp [k,groups]; omega
    let qs := ps.filter (5*k < ·)
    have hq : ∀ p ∈ qs, IsPrime p ∧ 5*k < p ∧ p ≤ 30*k := by
      intro p hh
      have hz := List.mem_filter.mp hh
      exact ⟨(hp p hz.1).1, of_decide_eq_true hz.2, Nat.le_trans (hp p hz.1).2 hu⟩
    have hdv := prod_dvd (ps := qs) (fun p h => (hq p h).1) (hd.filter _)
      (fun p h => shell_product_divisor (hq p h).1 (hq p h).2.1 (hq p h).2.2)
    have hbound := Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos (binom_pos ..) (binom_pos ..)) hdv)
      (shell_product_bound k)
    have hsq := Nat.pow_le_pow_left hbound 2
    have hlower := square_prod_lower (ps := qs) (b := b) (fun p h =>
      Nat.le_trans hv.1.2 (Nat.pow_le_pow_left (Nat.le_trans hl (Nat.le_of_lt (hq p h).2.1)) 2))
    rw [← Nat.pow_mul] at hsq
    have hlen := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans hlower hsq)
    have hb : qs.length ≤ 88*k/b := (Nat.le_div_iff_mul_le hv.1.1).mpr (by rw [Nat.mul_comm qs.length b]; omega)
    have hsmall := ih (ps := ps.filter (· ≤ 5*k)) (hd.filter _) hl (fun p h =>
      ⟨(hp p (List.mem_filter.mp h).1).1, of_decide_eq_true (List.mem_filter.mp h).2⟩) hv.2
    rw [filter_split ps (5*k)]; exact Nat.add_le_add hsmall hb

/-- The elementary prime-index bound required by the R4 infinite remainder. -/
theorem fourteen_mul_prime_count_lt {n : Nat} (hn : 300000000 ≤ n) {ps : List Nat}
    (hd : ps.Nodup) (hp : ∀ p ∈ ps, IsPrime p ∧ p ≤ n) : 14*ps.length < n := by
  have h := sixthBound_sound hd hn hp (bs := [51,45,40,35,30]) (by decide)
  simp [sixthBound, groups] at h
  omega

end CoveringSystems.PrimeIndex
